import AxisTrace

open scoped Quaternion Matrix BigOperators
namespace QuaternionMUB

def quaternionBasis (i : Fin 4) : H := ![1,qI,qJ,qK] i

def sandwichMatrix (x y : H) (i j : Fin 4) : ℝ :=
  coordinates (x * quaternionBasis j * y) i

lemma sandwich_expansion (x y v : H) (i : Fin 4) :
    coordinates (x*v*y) i =
      ∑ j, coordinates v j * sandwichMatrix x y i j := by
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp [sandwichMatrix, quaternionBasis, coordinates, qI, qJ, qK] <;> ring

lemma sandwich_trace (x y : H) (hx : x.re=0) (hy : y.re=0) :
    ∑ i, sandwichMatrix x y i i = 0 := by
  rw [Fin.sum_univ_four]
  simp [sandwichMatrix, quaternionBasis, coordinates, qI, qJ, qK, hx, hy]
  ring

lemma sandwich_quadratic (x y v : H) :
    (star v * (x*v*y)).re =
      ∑ i, ∑ j, coordinates v i * coordinates v j * sandwichMatrix x y i j := by
  rw [← coordinates_dot]
  simp_rw [sandwich_expansion x y v, Finset.mul_sum, ← mul_assoc]

lemma edge_block_gram (p : Fin 6 → Fin 3 → H) (r : Fin 3) (i j : Fin 4)
    (hrow : edgeMatrix p * (edgeMatrix p)ᵀ = (3:ℝ) • 1) :
    (∑ c : Fin 6 × Fin 2,
      coordinates (edgeVector (p c.1) (planeCoordinate c.2) r) i *
        coordinates (edgeVector (p c.1) (planeCoordinate c.2) r) j) =
      if i=j then 3 else 0 := by
  have he := congrFun (congrFun hrow (r,i)) (r,j)
  change (∑ c : Fin 6 × Fin 2,
    coordinates (edgeVector (p c.1) (planeCoordinate c.2) r) i *
      coordinates (edgeVector (p c.1) (planeCoordinate c.2) r) j) = _ at he
  by_cases hij : i = j <;> simpa [hij] using he

theorem axes_cross_moment (p : Fin 6 → Fin 3 → H) (r : Fin 3) (x y : H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k)
    (hx : x.re=0) (hy : y.re=0) :
    (∑ b, (star (axis (p b r)) * x).re *
      (star (axis (p b (r+1))) * y).re) = 0 := by
  let v := fun c : Fin 6 × Fin 2 => edgeVector (p c.1) (planeCoordinate c.2) r
  have hrow := edge_row_gram p hunit hflat
  have htrace : (∑ c, (star (v c) * (x * v c * y)).re) = 0 := by
    simp_rw [sandwich_quadratic]
    rw [Finset.sum_comm]
    have he (i : Fin 4) :
        (∑ c, ∑ j, coordinates (v c) i * coordinates (v c) j * sandwichMatrix x y i j) =
          3 * sandwichMatrix x y i i := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      change (∑ j, (∑ c : Fin 6 × Fin 2,
        coordinates (edgeVector (p c.1) (planeCoordinate c.2) r) i *
          coordinates (edgeVector (p c.1) (planeCoordinate c.2) r) j) *
            sandwichMatrix x y i j) = _
      simp_rw [edge_block_gram p r _ _ hrow, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [he, ← Finset.mul_sum, sandwich_trace x y hx hy, mul_zero]
  rw [Fintype.sum_prod_type] at htrace
  have he (b : Fin 6) :
      (∑ k : Fin 2,
        (star (v (b,k)) * (x * v (b,k) * y)).re) =
        -(2 * (star (axis (p b r)) * x).re * (star (axis (p b (r+1))) * y).re) := by
    rw [Fin.sum_univ_two]
    have hk₀ : fromParts (planeCoordinate 0) 0 = (1:H) := by
      apply QuaternionAlgebra.ext <;> simp [fromParts, planeCoordinate]
    have hk₁ : fromParts (planeCoordinate 1) 0 = qI := by
      apply QuaternionAlgebra.ext <;> simp [fromParts, planeCoordinate, qI]
    simpa only [v, edgeVector, hk₀, hk₁, mul_one] using
      (edge_axis_trace (p b r) (p b (r+1)) x y (hunit b r) (hunit b (r+1)) hx hy)
  simp_rw [he, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum] at htrace
  linarith only [htrace]

end QuaternionMUB
