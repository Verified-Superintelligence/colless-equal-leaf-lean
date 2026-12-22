module

public import Rigidity
public import Mathlib.Tactic.LinearCombination

/-! # A binary root witnessing failure of soundness -/

@[expose] public section

namespace Colless

private theorem realize (f : ℕ → ℤ) (D : Score)
    (hD : ∀ k z, D k (fun _ => z) = 0) {w : List ℕ} (hw : allowed w) :
    ∃ t, size f t = value f w ∧ index f D t = 0 ∧ ∀ v, shape t v ↔ v = w := by
  induction w with
  | nil => exact ⟨.leaf, rfl, rfl, fun _ => Iff.rfl⟩
  | cons a w ih =>
    obtain ⟨t,hs,hi,ht⟩ := ih (fun d hd => hw d (by simp [hd]))
    obtain ⟨k,rfl⟩ : ∃ k, a = k+2 := by
      have := hw a (by simp)
      exact ⟨a-2, by omega⟩
    refine ⟨.node k (fun _ => t), ?_, ?_, ?_⟩
    · simp [size,value,hs]
    · simp [index,hD,hi]
    · intro v
      simp [shape,ht]

theorem unsound (f : ℕ → ℤ) (D : Score)
    (hD : ∀ k z, D k (fun _ => z) = 0) : ¬ sound f D := by
  obtain ⟨u,v,hu,hv,hne,_,_,he⟩ := collision f
  obtain ⟨s,hs,is,ss⟩ := realize f D hD hu
  obtain ⟨t,ht,it,st⟩ := realize f D hD hv
  let c : Fin (0+2) → Tree := fun i => if i = 0 then s else t
  have sizes : (fun i => size f (c i)) = fun _ => value f v := by
    funext i
    unfold c
    split <;> simp [hs,ht,he]
  have zeros : ∀ i, index f D (c i) = 0 := by
    intro i
    unfold c
    split <;> assumption
  have hz : index f D (.node 0 c) = 0 := by
    rw [index, sizes, hD, Finset.sum_eq_zero (fun i _ => zeros i), add_zero]
  intro h
  obtain ⟨w,hw⟩ := (h _).mp hz
  rw [shape] at hw
  obtain ⟨r,_,hr⟩ := hw
  have hr₀ : shape s r := by simpa [c] using hr 0
  have hr₁ : shape t r := by simpa [c] using hr 1
  exact hne (((ss r).mp hr₀).symm.trans ((st r).mp hr₁))

theorem unsound_nat (f : ℕ → ℕ) (D : Score)
    (hD : ∀ k z, D k (fun _ => z) = 0) : ¬ sound (fun k => ↑(f k)) D :=
  unsound _ D hD

private theorem expandValue (f : ℕ → ℝ) {w : List ℕ} (h : allowed w) :
    realValue f w = w.prod * f 0 + ((w.prod:ℝ) - 1) * f 2 +
      freq 3 w * (f 3 - 2 * f 2) + freq 4 w * (f 4 - 3 * f 2) := by
  induction w with
  | nil => simp [realValue, freq]
  | cons a w ih =>
    specialize ih (fun d hd => h d (by simp [hd]))
    rcases h a (by simp) with rfl | rfl | rfl <;>
      norm_num [realValue, freq, ih] <;> ring

private theorem valueCast (g : ℕ → ℤ) (w : List ℕ) :
    realValue (fun i => ↑(g i)) w = (value g w : ℝ) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [realValue, value, ih]

private theorem transport (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0)
    (A B x y : ℝ) (hr : (a:ℝ)*A + (b:ℝ)*B = 0)
    (hs : x*b - y*a = 0) : x*A + y*B = 0 := by
  rcases h with ha | hb
  · apply mul_left_cancel₀ (show (a:ℝ) ≠ 0 by exact_mod_cast ha)
    linear_combination x * hr - B * hs
  · apply mul_left_cancel₀ (show (b:ℝ) ≠ 0 by exact_mod_cast hb)
    linear_combination y * hr + A * hs

theorem same_depth (f : ℕ → ℝ) (h : related f) :
    ∃ u v : List ℕ, allowed u ∧ allowed v ∧ u ≠ v ∧ u.length = v.length ∧
      u.prod = v.prod ∧ realValue f u = realValue f v := by
  obtain ⟨a,b,hab,hr⟩ := h
  let g : ℕ → ℤ := fun d => if d = 3 then b else if d = 4 then -a else 0
  obtain ⟨u,v,hu,hv,hn,hl,hp,he⟩ := collision g
  refine ⟨u,v,hu,hv,hn,hl,hp,?_⟩
  have hs := congrArg (fun z : ℤ => (z:ℝ)) he
  change (value g u:ℝ) = (value g v:ℝ) at hs
  rw [← valueCast, ← valueCast, expandValue _ hu, expandValue _ hv] at hs
  norm_num [g] at hs
  have ht := transport a b hab _ _ ((freq 3 u:ℝ) - freq 3 v)
    ((freq 4 u:ℝ) - freq 4 v) hr (by linarith)
  rw [expandValue f hu, expandValue f hv, hp]
  linarith

theorem classification (f : ℕ → ℝ) :
    (∃ u v : List ℕ, allowed u ∧ allowed v ∧ u ≠ v ∧ u.prod = v.prod ∧
      realValue f u = realValue f v) ↔ related f := by
  constructor
  · rintro ⟨u,v,hu,hv,hn,hp,he⟩
    refine ⟨(freq 3 u:ℤ) - freq 3 v, (freq 4 u:ℤ) - freq 4 v, ?_, ?_⟩
    · by_contra bad
      push Not at bad
      exact hn (recover hu hv hp (by omega) (by omega))
    · rw [expandValue f hu, expandValue f hv, hp] at he
      push_cast
      linarith
  · intro h
    obtain ⟨u,v,hu,hv,hn,_,hp,he⟩ := same_depth f h
    exact ⟨u,v,hu,hv,hn,hp,he⟩

end Colless
