import SolidMetricCertificate

namespace Solid6x4

private def R := solidArc 6 ![8, 49, 11, 34, 45, 5]

private def distances : Fin 6 → Fin 6 → ℕ :=
  ![![0, 2, 3, 1, 3, 2], ![1, 0, 2, 2, 1, 1], ![1, 1, 0, 1, 2, 2], ![2, 1, 2, 0, 2, 1], ![1, 2, 1, 1, 0, 1], ![1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 6) := {1, 2, 3, 4}

private def obligations : Fin 4 → Fin 6 × Fin 6 :=
  ![(1, 3), (2, 5), (3, 0), (4, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 6 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 6 →
      distances w v < 6 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 6 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 6,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 6 → Fin 6 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 6), solidResolves (solidDist R) (S : Set (Fin 6)) ∧
      S.card = m} = 4 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid6x4

namespace Solid6x5

private def R := solidArc 6 ![6, 16, 50, 39, 9, 19]

private def distances : Fin 6 → Fin 6 → ℕ :=
  ![![0, 1, 1, 3, 2, 2], ![2, 0, 3, 2, 1, 3], ![2, 1, 0, 2, 1, 1], ![1, 1, 1, 0, 2, 1], ![1, 2, 2, 1, 0, 2], ![1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 6) := {0, 2, 3, 4, 5}

private def obligations : Fin 5 → Fin 6 × Fin 6 :=
  ![(1, 5), (2, 1), (3, 4), (4, 1), (5, 2)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 6 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 6 →
      distances w v < 6 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 6 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 6,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 6 → Fin 6 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 6), solidResolves (solidDist R) (S : Set (Fin 6)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid6x5

namespace Solid6x6

private def R := solidArc 6 ![34, 28, 49, 53, 33, 2]

private def distances : Fin 6 → Fin 6 → ℕ :=
  ![![0, 1, 2, 2, 2, 1], ![2, 0, 1, 1, 1, 2], ![1, 2, 0, 3, 1, 1], ![1, 2, 1, 0, 1, 1], ![1, 2, 3, 3, 0, 1], ![3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 6) := {0, 1, 2, 3, 4, 5}

private def obligations : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 5), (1, 5), (2, 4), (3, 4), (4, 2), (5, 0)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 6 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 6 →
      distances w v < 6 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 6 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 6,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 6 → Fin 6 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 6), solidResolves (solidDist R) (S : Set (Fin 6)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid6x6

namespace Solid7x5

private def R := solidArc 7 ![126, 16, 98, 22, 68, 90, 10]

private def distances : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1], ![7, 0, 2, 3, 1, 3, 2], ![7, 1, 0, 2, 2, 1, 1], ![7, 1, 1, 0, 1, 2, 2], ![7, 2, 1, 2, 0, 2, 1], ![7, 1, 2, 1, 1, 0, 1], ![7, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 7) := {0, 2, 3, 4, 5}

private def obligations : Fin 5 → Fin 7 × Fin 7 :=
  ![(0, 6), (2, 4), (3, 6), (4, 1), (5, 6)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 7 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 7 →
      distances w v < 7 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 7 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 7,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 7 → Fin 7 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 7), solidResolves (solidDist R) (S : Set (Fin 7)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid7x5

namespace Solid7x6

private def R := solidArc 7 ![126, 12, 32, 100, 78, 18, 38]

private def distances : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1], ![7, 0, 1, 1, 3, 2, 2], ![7, 2, 0, 3, 2, 1, 3], ![7, 2, 1, 0, 2, 1, 1], ![7, 1, 1, 1, 0, 2, 1], ![7, 1, 2, 2, 1, 0, 2], ![7, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 7) := {0, 1, 3, 4, 5, 6}

private def obligations : Fin 6 → Fin 7 × Fin 7 :=
  ![(0, 6), (2, 6), (3, 2), (4, 5), (5, 2), (6, 3)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 7 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 7 →
      distances w v < 7 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 7 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 7,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 7 → Fin 7 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 7), solidResolves (solidDist R) (S : Set (Fin 7)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid7x6

namespace Solid7x7

private def R := solidArc 7 ![126, 68, 56, 98, 106, 66, 4]

private def distances : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1], ![7, 0, 1, 2, 2, 2, 1], ![7, 2, 0, 1, 1, 1, 2], ![7, 1, 2, 0, 3, 1, 1], ![7, 1, 2, 1, 0, 1, 1], ![7, 1, 2, 3, 3, 0, 1], ![7, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 7) := {0, 1, 2, 3, 4, 5, 6}

private def obligations : Fin 7 → Fin 7 × Fin 7 :=
  ![(0, 6), (1, 6), (2, 6), (3, 5), (4, 5), (5, 3), (6, 1)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 7 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 7 →
      distances w v < 7 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 7 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 7,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 7 → Fin 7 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 7), solidResolves (solidDist R) (S : Set (Fin 7)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid7x7

namespace Solid8x5

private def R := solidArc 8 ![130, 24, 107, 177, 101, 67, 139, 54]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 2, 2, 2, 2, 3, 1], ![2, 0, 2, 1, 1, 2, 2, 2], ![1, 1, 0, 1, 2, 1, 1, 2], ![1, 2, 2, 0, 1, 1, 2, 1], ![1, 2, 1, 2, 0, 1, 1, 2], ![1, 1, 3, 2, 2, 0, 1, 2], ![1, 1, 2, 1, 2, 2, 0, 1], ![2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 8) := {2, 3, 4, 6, 7}

private def obligations : Fin 5 → Fin 8 × Fin 8 :=
  ![(0, 3), (2, 5), (3, 1), (6, 5), (7, 0)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x5

namespace Solid8x6

private def R := solidArc 8 ![254, 252, 32, 196, 44, 136, 180, 20]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1], ![8, 0, 1, 1, 1, 1, 1, 1], ![8, 8, 0, 2, 3, 1, 3, 2], ![8, 8, 1, 0, 2, 2, 1, 1], ![8, 8, 1, 1, 0, 1, 2, 2], ![8, 8, 2, 1, 2, 0, 2, 1], ![8, 8, 1, 2, 1, 1, 0, 1], ![8, 8, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 8) := {0, 1, 3, 4, 5, 6}

private def obligations : Fin 6 → Fin 8 × Fin 8 :=
  ![(0, 7), (1, 7), (3, 5), (4, 7), (5, 2), (6, 7)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x6

namespace Solid8x7

private def R := solidArc 8 ![254, 252, 24, 64, 200, 156, 36, 76]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1], ![8, 0, 1, 1, 1, 1, 1, 1], ![8, 8, 0, 1, 1, 3, 2, 2], ![8, 8, 2, 0, 3, 2, 1, 3], ![8, 8, 2, 1, 0, 2, 1, 1], ![8, 8, 1, 1, 1, 0, 2, 1], ![8, 8, 1, 2, 2, 1, 0, 2], ![8, 8, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 8) := {0, 1, 2, 4, 5, 6, 7}

private def obligations : Fin 7 → Fin 8 × Fin 8 :=
  ![(0, 7), (1, 7), (3, 7), (4, 3), (5, 6), (6, 3), (7, 4)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x7

namespace Solid8x8

private def R := solidArc 8 ![254, 252, 136, 112, 196, 212, 132, 8]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1], ![8, 0, 1, 1, 1, 1, 1, 1], ![8, 8, 0, 1, 2, 2, 2, 1], ![8, 8, 2, 0, 1, 1, 1, 2], ![8, 8, 1, 2, 0, 3, 1, 1], ![8, 8, 1, 2, 1, 0, 1, 1], ![8, 8, 1, 2, 3, 3, 0, 1], ![8, 8, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}

private def obligations : Fin 8 → Fin 8 × Fin 8 :=
  ![(0, 7), (1, 7), (2, 7), (3, 7), (4, 6), (5, 6), (6, 4), (7, 2)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x8

namespace Solid9x5

private def R := solidArc 9 ![214, 224, 378, 307, 290, 65, 24, 124, 227]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 2, 1, 2, 1, 1, 2], ![2, 0, 2, 2, 2, 1, 1, 1, 3], ![2, 1, 0, 1, 1, 1, 1, 2, 1], ![1, 1, 2, 0, 1, 1, 2, 2, 1], ![2, 1, 3, 3, 0, 1, 2, 2, 1], ![1, 2, 2, 2, 2, 0, 1, 2, 3], ![2, 2, 3, 1, 1, 2, 0, 3, 2], ![2, 2, 1, 1, 1, 1, 1, 0, 2], ![1, 1, 2, 2, 2, 1, 1, 1, 0]]

private def resolving : Finset (Fin 9) := {0, 2, 3, 7, 8}

private def obligations : Fin 5 → Fin 9 × Fin 9 :=
  ![(0, 5), (2, 7), (3, 6), (7, 6), (8, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x5

namespace Solid9x6

private def R := solidArc 9 ![510, 260, 48, 214, 354, 202, 134, 278, 108]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 2, 2, 2, 2, 3, 1], ![9, 2, 0, 2, 1, 1, 2, 2, 2], ![9, 1, 1, 0, 1, 2, 1, 1, 2], ![9, 1, 2, 2, 0, 1, 1, 2, 1], ![9, 1, 2, 1, 2, 0, 1, 1, 2], ![9, 1, 1, 3, 2, 2, 0, 1, 2], ![9, 1, 1, 2, 1, 2, 2, 0, 1], ![9, 2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 9) := {0, 3, 4, 5, 7, 8}

private def obligations : Fin 6 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 4), (3, 6), (4, 2), (7, 6), (8, 1)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x6

namespace Solid9x7

private def R := solidArc 9 ![510, 508, 504, 64, 392, 88, 272, 360, 40]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 1, 1, 1, 1, 1, 1], ![9, 9, 0, 1, 1, 1, 1, 1, 1], ![9, 9, 9, 0, 2, 3, 1, 3, 2], ![9, 9, 9, 1, 0, 2, 2, 1, 1], ![9, 9, 9, 1, 1, 0, 1, 2, 2], ![9, 9, 9, 2, 1, 2, 0, 2, 1], ![9, 9, 9, 1, 2, 1, 1, 0, 1], ![9, 9, 9, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 9) := {0, 1, 2, 4, 5, 6, 7}

private def obligations : Fin 7 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 8), (2, 8), (4, 6), (5, 8), (6, 3), (7, 8)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x7

namespace Solid9x8

private def R := solidArc 9 ![510, 508, 504, 48, 128, 400, 312, 72, 152]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 1, 1, 1, 1, 1, 1], ![9, 9, 0, 1, 1, 1, 1, 1, 1], ![9, 9, 9, 0, 1, 1, 3, 2, 2], ![9, 9, 9, 2, 0, 3, 2, 1, 3], ![9, 9, 9, 2, 1, 0, 2, 1, 1], ![9, 9, 9, 1, 1, 1, 0, 2, 1], ![9, 9, 9, 1, 2, 2, 1, 0, 2], ![9, 9, 9, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7, 8}

private def obligations : Fin 8 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 8), (2, 8), (4, 8), (5, 4), (6, 7), (7, 4), (8, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x8

namespace Solid9x9

private def R := solidArc 9 ![510, 508, 504, 272, 224, 392, 424, 264, 16]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 1, 1, 1, 1, 1, 1], ![9, 9, 0, 1, 1, 1, 1, 1, 1], ![9, 9, 9, 0, 1, 2, 2, 2, 1], ![9, 9, 9, 2, 0, 1, 1, 1, 2], ![9, 9, 9, 1, 2, 0, 3, 1, 1], ![9, 9, 9, 1, 2, 1, 0, 1, 1], ![9, 9, 9, 1, 2, 3, 3, 0, 1], ![9, 9, 9, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6, 7, 8}

private def obligations : Fin 9 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 7), (6, 7), (7, 5), (8, 3)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 9 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x9

namespace Solid10x5

private def R := solidArc 10 ![930, 724, 273, 103, 841, 278, 421, 316, 522, 236]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 2, 2, 2, 1, 2, 1, 1, 1], ![2, 0, 1, 2, 1, 2, 1, 1, 2, 1], ![1, 2, 0, 2, 1, 2, 2, 2, 1, 2], ![1, 1, 1, 0, 2, 1, 1, 2, 2, 2], ![1, 2, 2, 1, 0, 2, 1, 2, 1, 1], ![2, 1, 1, 2, 1, 0, 2, 2, 1, 2], ![1, 2, 1, 2, 2, 1, 0, 1, 1, 2], ![2, 2, 1, 1, 1, 1, 2, 0, 1, 2], ![2, 1, 2, 1, 2, 2, 2, 2, 0, 1], ![2, 2, 1, 1, 2, 1, 1, 1, 2, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 3, 4, 7}

private def obligations : Fin 5 → Fin 10 × Fin 10 :=
  ![(0, 6), (1, 5), (4, 2), (5, 0), (6, 9)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x5

namespace Solid10x6

private def R := solidArc 10 ![1022, 428, 448, 756, 614, 580, 130, 48, 248, 454]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 2, 1, 2, 1, 1, 2], ![10, 2, 0, 2, 2, 2, 1, 1, 1, 3], ![10, 2, 1, 0, 1, 1, 1, 1, 2, 1], ![10, 1, 1, 2, 0, 1, 1, 2, 2, 1], ![10, 2, 1, 3, 3, 0, 1, 2, 2, 1], ![10, 1, 2, 2, 2, 2, 0, 1, 2, 3], ![10, 2, 2, 3, 1, 1, 2, 0, 3, 2], ![10, 2, 2, 1, 1, 1, 1, 1, 0, 2], ![10, 1, 1, 2, 2, 2, 1, 1, 1, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 3, 4, 8, 9}

private def obligations : Fin 6 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 6), (3, 8), (4, 7), (8, 7), (9, 6)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x6

namespace Solid10x7

private def R := solidArc 10 ![1022, 1020, 520, 96, 428, 708, 404, 268, 556, 216]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 2, 2, 2, 2, 3, 1], ![10, 10, 2, 0, 2, 1, 1, 2, 2, 2], ![10, 10, 1, 1, 0, 1, 2, 1, 1, 2], ![10, 10, 1, 2, 2, 0, 1, 1, 2, 1], ![10, 10, 1, 2, 1, 2, 0, 1, 1, 2], ![10, 10, 1, 1, 3, 2, 2, 0, 1, 2], ![10, 10, 1, 1, 2, 1, 2, 2, 0, 1], ![10, 10, 2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 4, 5, 6, 8, 9}

private def obligations : Fin 7 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 5), (4, 7), (5, 3), (8, 7), (9, 2)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x7

namespace Solid10x8

private def R := solidArc 10 ![1022, 1020, 1016, 1008, 128, 784, 176, 544, 720, 80]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 0, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 10, 0, 2, 3, 1, 3, 2], ![10, 10, 10, 10, 1, 0, 2, 2, 1, 1], ![10, 10, 10, 10, 1, 1, 0, 1, 2, 2], ![10, 10, 10, 10, 2, 1, 2, 0, 2, 1], ![10, 10, 10, 10, 1, 2, 1, 1, 0, 1], ![10, 10, 10, 10, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 2, 3, 5, 6, 7, 8}

private def obligations : Fin 8 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 9), (3, 9), (5, 7), (6, 9), (7, 4), (8, 9)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x8

namespace Solid10x9

private def R := solidArc 10 ![1022, 1020, 1016, 1008, 96, 256, 800, 624, 144, 304]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 0, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 10, 0, 1, 1, 3, 2, 2], ![10, 10, 10, 10, 2, 0, 3, 2, 1, 3], ![10, 10, 10, 10, 2, 1, 0, 2, 1, 1], ![10, 10, 10, 10, 1, 1, 1, 0, 2, 1], ![10, 10, 10, 10, 1, 2, 2, 1, 0, 2], ![10, 10, 10, 10, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 2, 3, 4, 6, 7, 8, 9}

private def obligations : Fin 9 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 9), (3, 9), (5, 9), (6, 5), (7, 8), (8, 5), (9, 6)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 9 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x9

namespace Solid10x10

private def R := solidArc 10 ![1022, 1020, 1016, 1008, 544, 448, 784, 848, 528, 32]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 0, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 10, 0, 1, 2, 2, 2, 1], ![10, 10, 10, 10, 2, 0, 1, 1, 1, 2], ![10, 10, 10, 10, 1, 2, 0, 3, 1, 1], ![10, 10, 10, 10, 1, 2, 1, 0, 1, 1], ![10, 10, 10, 10, 1, 2, 3, 3, 0, 1], ![10, 10, 10, 10, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

private def obligations : Fin 10 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 8), (7, 8), (8, 6), (9, 4)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 10 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x10

namespace Solid11x6

private def R := solidArc 11 ![2046, 1860, 1448, 546, 206, 1682, 556, 842, 632, 1044, 472]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 2, 2, 2, 1, 2, 1, 1, 1], ![11, 2, 0, 1, 2, 1, 2, 1, 1, 2, 1], ![11, 1, 2, 0, 2, 1, 2, 2, 2, 1, 2], ![11, 1, 1, 1, 0, 2, 1, 1, 2, 2, 2], ![11, 1, 2, 2, 1, 0, 2, 1, 2, 1, 1], ![11, 2, 1, 1, 2, 1, 0, 2, 2, 1, 2], ![11, 1, 2, 1, 2, 2, 1, 0, 1, 1, 2], ![11, 2, 2, 1, 1, 1, 1, 2, 0, 1, 2], ![11, 2, 1, 2, 1, 2, 2, 2, 2, 0, 1], ![11, 2, 2, 1, 1, 2, 1, 1, 1, 2, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 4, 5, 8}

private def obligations : Fin 6 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 7), (2, 6), (5, 3), (6, 1), (7, 10)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x6

namespace Solid11x7

private def R := solidArc 11 ![2046, 2044, 856, 896, 1512, 1228, 1160, 260, 96, 496, 908]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 2, 1, 2, 1, 1, 2], ![11, 11, 2, 0, 2, 2, 2, 1, 1, 1, 3], ![11, 11, 2, 1, 0, 1, 1, 1, 1, 2, 1], ![11, 11, 1, 1, 2, 0, 1, 1, 2, 2, 1], ![11, 11, 2, 1, 3, 3, 0, 1, 2, 2, 1], ![11, 11, 1, 2, 2, 2, 2, 0, 1, 2, 3], ![11, 11, 2, 2, 3, 1, 1, 2, 0, 3, 2], ![11, 11, 2, 2, 1, 1, 1, 1, 1, 0, 2], ![11, 11, 1, 1, 2, 2, 2, 1, 1, 1, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 4, 5, 9, 10}

private def obligations : Fin 7 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 7), (4, 9), (5, 8), (9, 8), (10, 7)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x7

namespace Solid11x8

private def R := solidArc 11 ![2046, 2044, 2040, 1040, 192, 856, 1416, 808, 536, 1112, 432]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 2, 2, 2, 2, 3, 1], ![11, 11, 11, 2, 0, 2, 1, 1, 2, 2, 2], ![11, 11, 11, 1, 1, 0, 1, 2, 1, 1, 2], ![11, 11, 11, 1, 2, 2, 0, 1, 1, 2, 1], ![11, 11, 11, 1, 2, 1, 2, 0, 1, 1, 2], ![11, 11, 11, 1, 1, 3, 2, 2, 0, 1, 2], ![11, 11, 11, 1, 1, 2, 1, 2, 2, 0, 1], ![11, 11, 11, 2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 5, 6, 7, 9, 10}

private def obligations : Fin 8 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 6), (5, 8), (6, 4), (9, 8), (10, 3)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x8

namespace Solid11x9

private def R := solidArc 11 ![2046, 2044, 2040, 2032, 2016, 256, 1568, 352, 1088, 1440, 160]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 0, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 11, 0, 2, 3, 1, 3, 2], ![11, 11, 11, 11, 11, 1, 0, 2, 2, 1, 1], ![11, 11, 11, 11, 11, 1, 1, 0, 1, 2, 2], ![11, 11, 11, 11, 11, 2, 1, 2, 0, 2, 1], ![11, 11, 11, 11, 11, 1, 2, 1, 1, 0, 1], ![11, 11, 11, 11, 11, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 3, 4, 6, 7, 8, 9}

private def obligations : Fin 9 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (6, 8), (7, 10), (8, 5), (9, 10)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 9 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x9

namespace Solid11x10

private def R := solidArc 11 ![2046, 2044, 2040, 2032, 2016, 192, 512, 1600, 1248, 288, 608]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 0, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 11, 0, 1, 1, 3, 2, 2], ![11, 11, 11, 11, 11, 2, 0, 3, 2, 1, 3], ![11, 11, 11, 11, 11, 2, 1, 0, 2, 1, 1], ![11, 11, 11, 11, 11, 1, 1, 1, 0, 2, 1], ![11, 11, 11, 11, 11, 1, 2, 2, 1, 0, 2], ![11, 11, 11, 11, 11, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 7, 8, 9, 10}

private def obligations : Fin 10 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (6, 10), (7, 6), (8, 9), (9, 6), (10, 7)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 10 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x10

namespace Solid11x11

private def R := solidArc 11 ![2046, 2044, 2040, 2032, 2016, 1088, 896, 1568, 1696, 1056, 64]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 0, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 11, 0, 1, 2, 2, 2, 1], ![11, 11, 11, 11, 11, 2, 0, 1, 1, 1, 2], ![11, 11, 11, 11, 11, 1, 2, 0, 3, 1, 1], ![11, 11, 11, 11, 11, 1, 2, 1, 0, 1, 1], ![11, 11, 11, 11, 11, 1, 2, 3, 3, 0, 1], ![11, 11, 11, 11, 11, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

private def obligations : Fin 11 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 9), (8, 9), (9, 7), (10, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 11 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x11
