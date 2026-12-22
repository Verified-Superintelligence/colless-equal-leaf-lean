module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Interval

/-! # Trees, level shapes, additive sizes and the soundness criterion -/

@[expose] public section

namespace Colless

/-- An internal vertex has k+2 children. Indices just enumerate them. -/
inductive Tree where
  | leaf
  | node (k : ℕ) (children : Fin (k+2) → Tree)

/-- The sum of f(d) over all vertices of out-degree d, counting leaves with weight f(0). -/
def size (f : ℕ → ℤ) : Tree → ℤ
  | .leaf => f 0
  | .node k c => f (k+2) + ∑ i, size f (c i)

/-- A family of real scores, one for each arity k + 2, on tuples of integer child sizes. -/
abbrev Score := (k : ℕ) → (Fin (k+2) → ℤ) → ℝ

/-- Only the vanishing on constant inputs is needed. -/
noncomputable def index (f : ℕ → ℤ) (D : Score) : Tree → ℝ
  | .leaf => 0
  | .node k c => D k (fun i => size f (c i)) + ∑ i, index f D (c i)

/-- Each level has one prescribed degree. This ignores the order of children. -/
def shape : Tree → List ℕ → Prop
  | .leaf, w => w = []
  | .node k c, w => ∃ v, w = (k+2) :: v ∧ ∀ i, shape (c i) v

/-- For every tree, the index vanishes exactly when the tree is fully symmetric. -/
def sound (f : ℕ → ℤ) (D : Score) :=
  ∀ t, index f D t = 0 ↔ ∃ w, shape t w

/-- The integer size of a fully symmetric tree specified by its sequence of branching degrees from root to leaves. The empty sequence represents one leaf. -/
def value (f : ℕ → ℤ) : List ℕ → ℤ
  | [] => f 0
  | a :: w => f a + a * value f w

/-- Every letter of the level word belongs to {2, 3, 4}. -/
def allowed (w : List ℕ) := ∀ a ∈ w, a = 2 ∨ a = 3 ∨ a = 4

/-- Additive size of the level word with real weights. -/
noncomputable def realValue (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => f 0
  | a :: w => f a + a * realValue f w

/-- The two numbers f(3) − 2f(2) and f(4) − 3f(2) satisfy a nontrivial integer linear relation. -/
def related (f : ℕ → ℝ) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
    (a:ℝ) * (f 3 - 2 * f 2) + (b:ℝ) * (f 4 - 3 * f 2) = 0


/-- For every integer weighting, two distinct allowed words agree in depth, leaf count and size. -/
theorem collision (f : ℕ → ℤ) :
    ∃ u v : List ℕ, allowed u ∧ allowed v ∧ u ≠ v ∧ u.length = v.length ∧
      u.prod = v.prod ∧ value f u = value f v := by sorry

/-- Integer weights cannot yield a sound index when scores vanish on constant tuples. -/
theorem unsound (f : ℕ → ℤ) (D : Score)
    (hD : ∀ k z, D k (fun _ => z) = 0) : ¬ sound f D := by sorry

/-- The same failure of soundness holds for natural weights viewed as integers. -/
theorem unsound_nat (f : ℕ → ℕ) (D : Score)
    (hD : ∀ k z, D k (fun _ => z) = 0) : ¬ sound (fun k => ↑(f k)) D := by sorry

/-- An integer relation produces distinct allowed words of equal depth, leaf count and real size. -/
theorem same_depth (f : ℕ → ℝ) (h : related f) :
    ∃ u v : List ℕ, allowed u ∧ allowed v ∧ u ≠ v ∧ u.length = v.length ∧
      u.prod = v.prod ∧ realValue f u = realValue f v := by sorry

/-- Distinct allowed words with equal leaf count and real size exist exactly when the two adjusted weights satisfy a nontrivial integer relation. -/
theorem classification (f : ℕ → ℝ) :
    (∃ u v : List ℕ, allowed u ∧ allowed v ∧ u ≠ v ∧ u.prod = v.prod ∧
      realValue f u = realValue f v) ↔ related f := by sorry

end Colless
