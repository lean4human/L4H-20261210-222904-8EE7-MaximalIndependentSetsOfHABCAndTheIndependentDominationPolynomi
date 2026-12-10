import Mathlib

/-! Support graph `H(a,b,c)` of note.tex, Section 1: six disjoint independent
vertex classes `V_S`, `S` ranging over the nonempty proper subsets of `{1,2,3}`
(here `Fin 3`), with `|V_S| = ∏_{i ∈ S} param i`; two vertices are adjacent
exactly when the indices of their classes are disjoint. -/

/-- The class-size parameters `(a, b, c)` indexed by `Fin 3`. -/
def ZDParam (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]

/-- Supports: nonempty proper subsets of `{1,2,3}`. -/
abbrev ZDSupp := {S : Finset (Fin 3) // S.Nonempty ∧ S ≠ Finset.univ}

/-- Vertex set of `H(a,b,c)`. -/
abbrev ZDV (a b c : ℕ) := Σ S : ZDSupp, Fin (∏ i ∈ S.1, ZDParam a b c i)

/-- The graph `H(a,b,c)`. -/
def ZDH (a b c : ℕ) : SimpleGraph (ZDV a b c) where
  Adj u v := Disjoint u.1.1 v.1.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => u.1.2.1.ne_empty (Finset.disjoint_self_iff_empty _ |>.mp h)⟩

/-- Maximal independent set: independent and not properly contained in any
independent set. -/
def IsMaxIndep {V : Type} (G : SimpleGraph V) (t : Set V) : Prop :=
  G.IsIndepSet t ∧ ∀ u : Set V, G.IsIndepSet u → t ⊆ u → u = t

/-- `d_k`: number of maximal independent sets of size `k`, i.e. the
coefficients of the size-generating polynomial `D(G,x)`. -/
noncomputable def maxIndepCount {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {t : Finset V // t.card = k ∧ IsMaxIndep G (t : Set V)}

/-- Corollary (cor:domination). -/
def wishpool_target_prop : Prop :=
  (∀ a b c : ℕ, 1 ≤ a → a ≤ b → b ≤ c →
    (∀ t : Set (ZDV a b c), IsMaxIndep (ZDH a b c) t ↔
      (t = {x | x.1.1.card = 2} ∨ ∃ i : Fin 3, t = {x | i ∈ x.1.1})) ∧
    (∀ k : ℕ, maxIndepCount (ZDH a b c) k =
      (if k = a * b + a * c + b * c then 1 else 0) +
      (if k = a + (a * b + a * c) then 1 else 0) +
      (if k = b + (a * b + b * c) then 1 else 0) +
      (if k = c + (a * c + b * c) then 1 else 0))) ∧
  (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    let d : ℕ → ℕ := maxIndepCount (ZDH (p - 1) (q - 1) (r - 1))
    (¬ ∃ m, (∀ j, j < m → d j ≤ d (j + 1)) ∧ (∀ j, m ≤ j → d (j + 1) ≤ d j)) ∧
    ((∀ k, 1 ≤ k → d (k - 1) * d (k + 1) ≤ d k ^ 2) ↔
      |((r : ℤ) - 1) - ((p : ℤ) - 1) * ((q : ℤ) - 1)| ≠ 2))
