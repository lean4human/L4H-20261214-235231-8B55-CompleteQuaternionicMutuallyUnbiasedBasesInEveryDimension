import AxisRotation

open scoped Quaternion InnerProductSpace BigOperators
namespace QuaternionMUB

abbrev AxisSpace := EuclideanSpace ℝ (Fin 3)
abbrev SampleSpace := EuclideanSpace ℝ (Fin 6)

def imaginaryVector (q : H) : AxisSpace :=
  WithLp.toLp 2 ![q.imI,q.imJ,q.imK]

def imaginaryQuaternion (v : AxisSpace) : H := ⟨0,v 0,v 1,v 2⟩

lemma imaginaryVector_inner (q : H) (v : AxisSpace) :
    ⟪imaginaryVector q,v⟫_ℝ = (star q * imaginaryQuaternion v).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [imaginaryVector, imaginaryQuaternion, dotProduct, Fin.sum_univ_three]
  ring

lemma imaginaryQuaternion_vector (q : H) (hq : q.re=0) :
    imaginaryQuaternion (imaginaryVector q)=q := by
  apply QuaternionAlgebra.ext <;> simp [imaginaryVector,imaginaryQuaternion,hq]

lemma axis_vector_inner_self (q : H) (hq : modulusSq q=1) :
    ⟪imaginaryVector (axis q),imaginaryVector (axis q)⟫_ℝ = 1 := by
  rw [imaginaryVector_inner,imaginaryQuaternion_vector _ (axis_re_zero q hq),
    axis_dot_self q hq]

noncomputable def axisMap (p : Fin 6 → Fin 3 → H) (r : Fin 3) :
    AxisSpace →ₗ[ℝ] SampleSpace where
  toFun v := WithLp.toLp 2 (fun b => ⟪imaginaryVector (axis (p b r)),v⟫_ℝ)
  map_add' x y := by ext b; simp [inner_add_right]
  map_smul' c x := by ext b; simp [inner_smul_right]

lemma axis_map_apply (p : Fin 6 → Fin 3 → H) (r : Fin 3)
    (v : AxisSpace) (b : Fin 6) :
    axisMap p r v b = ⟪imaginaryVector (axis (p b r)),v⟫_ℝ := rfl

noncomputable def axisRange (p : Fin 6 → Fin 3 → H) (r : Fin 3) :
    Submodule ℝ SampleSpace := LinearMap.range (axisMap p r)

lemma axis_ranges_adjacent_ortho (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r))
    (r : Fin 3) : axisRange p r ⟂ axisRange p (r+1) := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,axis_map_apply,imaginaryVector_inner]
  simp_rw [mul_comm ((star (axis (p _ (r+1))) * imaginaryQuaternion y).re)]
  exact axes_cross_moment p r (imaginaryQuaternion x) (imaginaryQuaternion y)
    hunit hflat rfl rfl

lemma axis_ranges_ortho (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r))
    (r s : Fin 3) (hrs : r≠s) : axisRange p r ⟂ axisRange p s := by
  have hball : ∀ r s : Fin 3, r≠s → s=r+1 ∨ r=s+1 := by decide
  rcases hball r s hrs with h | h
  · rw [h]
    exact axis_ranges_adjacent_ortho p hunit hflat r
  · rw [h]
    exact (axis_ranges_adjacent_ortho p hunit hflat s).symm

end QuaternionMUB
