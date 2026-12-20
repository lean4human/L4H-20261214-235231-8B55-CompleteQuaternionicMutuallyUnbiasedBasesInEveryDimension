import EdgeSpaces

open scoped Quaternion ComplexConjugate BigOperators Matrix
namespace QuaternionMUB

def coordinates (q : H) : Fin 4 → ℝ := ![q.re,q.imI,q.imJ,q.imK]

lemma coordinates_dot (q p : H) :
    (∑ c, coordinates q c * coordinates p c) = (star q * p).re := by
  rw [Fin.sum_univ_four]
  simp [coordinates]

def planeCoordinate (k : Fin 2) : ℂ := ![1,Complex.I] k

lemma same_edge_dot (p : Fin 3 → H) (hu : ∀ i, modulusSq (p i) = 1)
    (k l : Fin 2) :
    realDot (edgeVector p (planeCoordinate k)) (edgeVector p (planeCoordinate l)) =
      if k=l then 3 else 0 := by
  unfold realDot edgeVector
  have hh (i : Fin 3) :
      (star (p i * fromParts (planeCoordinate k) 0 * star (p (i+1))) *
        (p i * fromParts (planeCoordinate l) 0 * star (p (i+1)))).re =
          if k=l then 1 else 0 := by
    rw [edge_inner_re, star_mul_unit _ (hu i), star_mul_unit _ (hu (i+1))]
    fin_cases k <;> fin_cases l <;>
      norm_num [planeCoordinate, complexPart, perpendicularPart, Complex.mul_re]
  simp_rw [hh]
  split <;> simp_all

def edgeMatrix (p : Fin 6 → Fin 3 → H) : Matrix (Fin 3 × Fin 4) (Fin 6 × Fin 2) ℝ :=
  fun row col => coordinates (edgeVector (p col.1) (planeCoordinate col.2) row.1) row.2

def edgeIndices : (Fin 3 × Fin 4) ≃ (Fin 6 × Fin 2) :=
  (finProdFinEquiv : (Fin 3 × Fin 4) ≃ Fin 12).trans
    (finProdFinEquiv : (Fin 6 × Fin 2) ≃ Fin 12).symm

lemma edge_column_gram (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k) :
    (edgeMatrix p)ᵀ * edgeMatrix p = (3:ℝ) • (1 : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℝ) := by
  ext a b
  rcases a with ⟨a,k⟩
  rcases b with ⟨b,l⟩
  change (∑ row : Fin 3 × Fin 4,
    coordinates (edgeVector (p a) (planeCoordinate k) row.1) row.2 *
      coordinates (edgeVector (p b) (planeCoordinate l) row.1) row.2) = _
  rw [Fintype.sum_prod_type]
  simp_rw [coordinates_dot]
  change realDot (edgeVector (p a) (planeCoordinate k)) (edgeVector (p b) (planeCoordinate l)) = _
  by_cases hab : a=b
  · subst b
    rw [same_edge_dot _ (hunit a)]
    by_cases hkl : k=l <;> simp [hkl, Matrix.one_apply]
  · rw [edge_spaces_orthogonal _ _ _ _ (hflat a b hab)]
    simp [hab, Matrix.one_apply]

theorem edge_row_gram (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k) :
    edgeMatrix p * (edgeMatrix p)ᵀ = (3:ℝ) • (1 : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ) := by
  let W := edgeMatrix p
  have h : Wᵀ * ((1/3:ℝ) • W) = 1 := by
    rw [Matrix.mul_smul, edge_column_gram p hunit hflat, smul_smul]
    norm_num
  have h' := (Matrix.mul_eq_one_comm_of_equiv edgeIndices.symm).mp h
  rw [Matrix.smul_mul] at h'
  calc
    W * Wᵀ = (3:ℝ) • ((1/3:ℝ) • (W * Wᵀ)) := by rw [smul_smul]; norm_num
    _ = _ := by rw [h']

end QuaternionMUB
