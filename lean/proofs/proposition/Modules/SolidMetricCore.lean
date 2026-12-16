import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

open Quiver

noncomputable def solidDist {α : Type} (R : α → α → Prop) (u v : α) : ℕ∞ :=
  letI : Quiver α := ⟨fun a b => PLift (R a b)⟩
  ⨅ p : Path u v, (p.length : ℕ∞)

def solidResolves {α : Type} (d : α → α → ℕ∞) (S : Set α) : Prop :=
  ∀ (v : α) (X : Set α), X.Nonempty → X ≠ {v} →
    ∃ w ∈ S, d w v ≠ ⨅ x : X, d w x

def solidOrdered {α : Type} (d : α → α → ℕ∞) (S : Set α) : Prop :=
  ∀ u v, u ≠ v → ∃ w ∈ S, d w u < d w v

theorem solidResolves_iff_ordered {α : Type} (d : α → α → ℕ∞) (S : Set α) :
    solidResolves d S ↔ solidOrdered d S := by
  classical
  constructor
  · intro h u v hne
    let X : Set α := {u,v}
    have hu : u ∈ X := by simp [X]
    have hv : v ∈ X := by simp [X]
    have hx : X ≠ {v} := by
      intro e
      exact hne (by simpa [e] using hu)
    obtain ⟨w,hw,hd⟩ := h v X ⟨u,hu⟩ hx
    refine ⟨w,hw,?_⟩
    by_contra! hle
    apply hd
    apply le_antisymm
    · apply le_iInf
      intro x
      have hx : x.val ∈ ({u,v} : Set α) := x.property
      have he : x.val = u ∨ x.val = v := (Set.mem_insert_iff.mp hx).imp id Set.mem_singleton_iff.mp
      rcases he with he | he
      · simpa only [he] using hle
      · simp [he]
    · exact iInf_le (fun x : X => d w x) ⟨v,hv⟩
  · intro h v X hX hne
    have hu : ∃ u ∈ X, u ≠ v := by
      by_contra! hall
      apply hne
      obtain ⟨x,hx⟩ := hX
      have hv : v ∈ X := hall x hx ▸ hx
      ext a
      simpa using ⟨fun ha => hall a ha, fun ha => ha ▸ hv⟩
    obtain ⟨u,hu,hne⟩ := hu
    obtain ⟨w,hw,hd⟩ := h u v hne
    refine ⟨w,hw,?_⟩
    have hl := iInf_le (fun x : X => d w x) ⟨u,hu⟩
    exact (lt_of_le_of_lt hl hd).ne.symm

theorem solidDist_eq_of_labels {α : Type} (R : α → α → Prop) (w : α)
    (d : α → ℕ∞) (h₀ : d w = 0)
    (hstep : ∀ u v, R u v → d v ≤ d u + 1)
    (hpred : ∀ v (k : ℕ), v ≠ w → d v = (k : ℕ∞) →
      ∃ u, R u v ∧ d u + 1 = (k : ℕ∞)) :
    ∀ v, solidDist R w v = d v := by
  let _ : Quiver α := ⟨fun a b => PLift (R a b)⟩
  have hlow {v : α} (p : Path w v) : d v ≤ (p.length : ℕ∞) := by
    induction p with
    | nil => simpa using h₀.le
    | @cons u v p e ih =>
      have h := (hstep u v e.down).trans (add_le_add_left ih 1)
      simpa [Path.length_cons, Nat.cast_add] using h
  have hpath (k : ℕ) (v : α) (hv : d v = (k : ℕ∞)) : ∃ p : Path w v, p.length = k := by
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases he : v = w
      · subst v
        have hk : k = 0 := by exact_mod_cast (hv.symm.trans h₀)
        exact ⟨Path.nil, hk.symm⟩
      · obtain ⟨u,hu,hdu⟩ := hpred v k he hv
        have hu' : d u ≠ ⊤ := by
          intro he
          rw [he, top_add] at hdu
          exact (ENat.natCast_ne_top k) hdu.symm
        obtain ⟨l,hl⟩ := WithTop.ne_top_iff_exists.mp hu'
        have hk : l + 1 = k := by
          rw [← hl] at hdu
          change (l : ℕ∞) + (1 : ℕ∞) = (k : ℕ∞) at hdu
          have hh : ((l + 1 : ℕ) : ℕ∞) = (k : ℕ∞) := by simpa only [Nat.cast_add, Nat.cast_one] using hdu
          exact_mod_cast hh
        obtain ⟨p,hp⟩ := ih l (by omega) u hl.symm
        exact ⟨p.cons ⟨hu⟩, by simpa [Path.length_cons, hp] using hk⟩
  intro v
  apply le_antisymm
  · change (⨅ p : Path w v, (p.length : ℕ∞)) ≤ d v
    by_cases ht : d v = ⊤
    · simp [ht]
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp ht
    obtain ⟨p,hp⟩ := hpath k v hk.symm
    have hv : (k : ℕ∞) = d v := hk
    rw [← hv, ← hp]
    exact iInf_le _ p
  · exact le_iInf hlow
