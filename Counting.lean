module

public import Definitions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Reciprocal mass and collisions at fixed depth and leaf count -/

@[expose] public section

namespace Colless
open Finset

def pref (d : ℕ) (s : Finset (List ℕ)) := s.image (List.cons d)
def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => pref 2 (words n) ∪ (pref 3 (words n) ∪ pref 4 (words n))

private theorem separate (a b : ℕ) (s : Finset (List ℕ)) (h : a ≠ b) :
    Disjoint (pref a s) (pref b s) := by
  simp [disjoint_left, pref, Ne.symm h]

private theorem specs {n : ℕ} {w : List ℕ} (h : w ∈ words n) :
    allowed w ∧ w.length = n := by
  induction n generalizing w with
  | zero => simp [words] at h; simp [h, allowed]
  | succ n ih =>
    simp only [words, mem_union, pref, mem_image] at h
    rcases h with ⟨v,h,rfl⟩ | ⟨v,h,rfl⟩ | ⟨v,h,rfl⟩ <;>
      obtain ⟨ha,hl⟩ := ih h <;> simp [allowed] at ha ⊢ <;> simpa [hl] using ha

noncomputable def wt (w : List ℕ) : ℝ := 1 / (w.prod : ℝ)

private theorem scale (a : ℕ) (s : Finset (List ℕ)) :
    ∑ w ∈ pref a s, wt w = (1 / (a : ℝ)) * ∑ w ∈ s, wt w := by
  unfold pref
  rw [sum_image (by intro x _ y _ h; exact (List.cons.inj h).2), mul_sum]
  simp [wt, mul_comm]

theorem mass (n : ℕ) : ∑ w ∈ words n, wt w = ((13:ℝ)/12)^n := by
  induction n with
  | zero => simp [words, wt]
  | succ n ih =>
    rw [words, sum_union (disjoint_union_right.mpr
      ⟨separate _ _ _ (by decide), separate _ _ _ (by decide)⟩),
      sum_union (separate _ _ _ (by decide)), scale, scale, scale, ih, pow_succ]
    push_cast
    ring

private theorem factors {w : List ℕ} (h : allowed w) :
    ∃ a b : ℕ, a ≤ 2*w.length ∧ b ≤ w.length ∧ w.prod = 2^a * 3^b := by
  induction w with
  | nil => exact ⟨0,0,by simp⟩
  | cons x w ih =>
    obtain ⟨a,b,ha,hb,e⟩ := ih (fun d hd => h d (by simp [hd]))
    simp only [List.length_cons, List.prod_cons, e]
    rcases h x (by simp) with rfl | rfl | rfl
    · exact ⟨a+1,b,by omega,by omega,by ring⟩
    · exact ⟨a,b+1,by omega,by omega,by ring⟩
    · exact ⟨a+2,b,by omega,by omega,by ring⟩

def bound (f : ℕ → ℤ) := |f 0| + |f 2| + |f 3| + |f 4|

private theorem size_bound (f : ℕ → ℤ) {w : List ℕ} (h : allowed w) :
    |value f w| + bound f ≤ 2 * bound f * (w.prod : ℤ) := by
  have h0 := abs_nonneg (f 0)
  have h2 := abs_nonneg (f 2)
  have h3 := abs_nonneg (f 3)
  have h4 := abs_nonneg (f 4)
  induction w with
  | nil =>
    simp only [value, List.prod_nil, Nat.cast_one, mul_one, bound]
    omega
  | cons x w ih =>
    specialize ih (fun d hd => h d (by simp [hd]))
    rw [value, List.prod_cons, Nat.cast_mul]
    apply le_trans (add_le_add_left (abs_add_le _ _) _)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x : (0:ℤ) ≤ x)]
    have hb : |f x| + bound f ≤ (x:ℤ) * bound f := by
      unfold bound
      rcases h x (by simp) with rfl | rfl | rfl <;> norm_num <;> omega
    linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg x : (0:ℤ) ≤ x)]

def products (n : ℕ) :=
  ((range (2*n+1)) ×ˢ (range (n+1))).image (fun ab => (2:ℕ)^ab.1 * 3^ab.2)

private theorem covers (n : ℕ) : ∀ w ∈ words n, w.prod ∈ products n := by
  intro w hw
  obtain ⟨hv,hl⟩ := specs hw
  obtain ⟨a,b,ha,hb,e⟩ := factors hv
  exact mem_image.mpr ⟨(a,b),by simp [mem_product]; omega,e.symm⟩

private theorem fiber (n : ℕ) (p : ℕ) (hp : p ∈ products n) (f : ℕ → ℤ)
    (inj : Set.InjOn (value f) ↑((words n).filter (fun w => w.prod = p))) :
    ∑ w ∈ words n with w.prod = p, wt w ≤ 4 * (bound f : ℝ) + 1 := by
  have pos : 0 < p := by
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hp
    dsimp
    positivity
  let s := (words n).filter (fun w => w.prod = p)
  let m := 2 * bound f * (p:ℤ)
  have hb : 0 ≤ bound f := by unfold bound; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have hc : s.card ≤ (Icc (-m) m).card := by
    apply card_le_card_of_injOn (value f) _ inj
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    have hs := size_bound f (specs hw).1
    rw [he] at hs
    apply mem_Icc.mpr
    exact abs_le.mp (by unfold m; omega)
  rw [Int.card_Icc] at hc
  have hc' : (s.card:ℤ) ≤ (4 * bound f + 1) * p := by
    unfold m at hc hm
    have : (p:ℤ) ≥ 1 := by omega
    linarith [show (s.card:ℤ) ≤ 2 * (2 * bound f * p) + 1 by omega]
  calc
    _ = ∑ _w ∈ s, 1 / (p:ℝ) := sum_congr rfl (by
      intro w hw; rw [wt, (mem_filter.mp hw).2])
    _ = s.card / (p:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < p)).mpr
      exact_mod_cast hc'

private theorem large (C : ℝ) : ∃ n : ℕ, ((2*n+1:ℝ)*(n+1))*C < ((13:ℝ)/12)^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1:ℝ) < 13/12 by norm_num)).const_mul (6*C)
  rw [mul_zero] at h
  obtain ⟨n, hn, hh⟩ := ((Filter.eventually_ge_atTop (1:ℕ)).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  change 6*C*((n:ℝ)^2/((13:ℝ)/12)^n) < 1 at hh
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨n, ?_⟩
  by_cases hc : 0 ≤ C
  · apply lt_of_le_of_lt _ hh
    rw [mul_right_comm 6]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hc
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hc))
      (by positivity)

theorem collision (f : ℕ → ℤ) :
    ∃ u v : List ℕ, allowed u ∧ allowed v ∧ u ≠ v ∧ u.length = v.length ∧
      u.prod = v.prod ∧ value f u = value f v := by
  let C := 4 * (bound f : ℝ) + 1
  obtain ⟨n,hn⟩ := large C
  by_contra bad
  have hb : 0 ≤ bound f := by unfold bound; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  apply not_le.mpr hn
  rw [← mass, ← sum_fiberwise_of_maps_to (covers n) wt]
  calc
    _ ≤ ∑ _p ∈ products n, C := by
      apply sum_le_sum
      intro p hp
      apply fiber n p hp f
      intro u hu v hv he
      obtain ⟨hu,eu⟩ := mem_filter.mp hu
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      by_contra hne
      exact bad ⟨u,v,(specs hu).1,(specs hv).1,hne,(specs hu).2.trans (specs hv).2.symm,
        eu.trans ev.symm,he⟩
    _ = ((products n).card:ℝ) * C := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hc
      have h : (products n).card ≤ (2*n+1)*(n+1) := by
        unfold products
        exact le_trans card_image_le (by simp)
      exact_mod_cast h

end Colless
