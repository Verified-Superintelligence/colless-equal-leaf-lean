module

public import Counting

/-! # Recovering the level word from degree counts -/

@[expose] public section

namespace Colless

/-- Number of internal vertices of degree j. -/
def freq (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: w => (if j = a then 1 else 0) + a * freq j w

private theorem balance {w : List ℕ} (hw : allowed w) :
    w.prod = freq 2 w + 2 * freq 3 w + 3 * freq 4 w + 1 := by
  induction w with
  | nil => simp [freq]
  | cons a w ih =>
    specialize ih (fun d h => hw d (by simp [h]))
    rcases hw a (by simp) with rfl | rfl | rfl <;> norm_num [freq,ih] <;> omega

private theorem freq_lt (j : ℕ) {w : List ℕ} (hw : allowed w) : freq j w < w.prod := by
  induction w with
  | nil => simp [freq]
  | cons a w ih =>
    specialize ih (fun d h => hw d (by simp [h]))
    rw [freq, List.prod_cons]
    rcases hw a (by simp) with rfl | rfl | rfl <;> split <;> omega

private theorem extend (j a : ℕ) (w : List ℕ) :
    freq j (w ++ [a]) = freq j w + w.prod * (if j = a then 1 else 0) := by
  induction w with
  | nil => simp [freq]
  | cons x w ih =>
    rw [List.cons_append, freq, ih, freq, List.prod_cons]
    ring

private theorem last_max {w : List ℕ} (hw : allowed w) (a j : ℕ) (hne : j ≠ a) :
    freq j (w ++ [a]) < freq a (w ++ [a]) := by
  simp [extend, hne]
  exact lt_of_lt_of_le (freq_lt j hw) (by omega)

private theorem allowedInit {w : List ℕ} {a : ℕ} (h : allowed (w ++ [a])) : allowed w :=
  fun d hd => h d (List.mem_append_left _ hd)

private theorem last_mem {w : List ℕ} {a : ℕ} (h : allowed (w ++ [a])) :
    a = 2 ∨ a = 3 ∨ a = 4 := h a (by simp)

theorem recover {u v : List ℕ} (hu : allowed u) (hv : allowed v)
    (hp : u.prod = v.prod) (h3 : freq 3 u = freq 3 v) (h4 : freq 4 u = freq 4 v) :
    u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b =>
      have := freq_lt 2 (allowedInit hv)
      simp only [List.prod_append, List.prod_singleton, List.prod_nil] at hp
      rcases last_mem hv with rfl | rfl | rfl <;> omega
  | append_singleton u a ih =>
    induction v using List.reverseRecOn with
    | nil =>
      have := freq_lt 2 (allowedInit hu)
      simp only [List.prod_append, List.prod_singleton, List.prod_nil] at hp
      rcases last_mem hu with rfl | rfl | rfl <;> omega
    | append_singleton v b =>
      have h2 : freq 2 (u ++ [a]) = freq 2 (v ++ [b]) := by
        have := balance hu
        have := balance hv
        omega
      have e : a = b := by
        by_contra h
        have hl := last_max (allowedInit hu) a b (Ne.symm h)
        have hr := last_max (allowedInit hv) b a h
        rcases last_mem hu with rfl | rfl | rfl <;>
          rcases last_mem hv with rfl | rfl | rfl <;> omega
      subst b
      simp only [List.prod_append, List.prod_singleton] at hp
      have ep : u.prod = v.prod := by
        rcases last_mem hu with rfl | rfl | rfl <;> omega
      simp only [extend, ep, Nat.add_right_cancel_iff] at h3 h4
      rw [ih (allowedInit hu) (allowedInit hv) ep h3 h4]

end Colless
