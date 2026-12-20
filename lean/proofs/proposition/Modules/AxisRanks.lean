import AxisPlanarity

open scoped Quaternion InnerProductSpace BigOperators
namespace QuaternionMUB

lemma axisVector_not_smul (p q : H) (hp : modulusSq p=1) (hq : modulusSq q=1)
    (h₁ : axis q ≠ axis p) (h₂ : axis q ≠ -axis p) :
    ∀ a : ℝ, a • imaginaryVector (axis p) ≠ imaginaryVector (axis q) := by
  intro a he
  have hh := congrArg (fun x : AxisSpace => ⟪x,x⟫_ℝ) he
  rw [real_inner_smul_left,real_inner_smul_right,axis_vector_inner_self p hp,
    axis_vector_inner_self q hq,mul_one] at hh
  have hh' : (a-1)*(a+1)=0 := by nlinarith only [hh]
  rcases mul_eq_zero.mp hh' with ha | ha
  · have hval : a=1 := sub_eq_zero.mp ha
    apply h₁
    have he' := congrArg imaginaryQuaternion he
    simp only [hval,one_smul,imaginaryQuaternion_vector _ (axis_re_zero p hp),
      imaginaryQuaternion_vector _ (axis_re_zero q hq)] at he'
    exact he'.symm
  · have hval : a = -1 := eq_neg_of_add_eq_zero_left ha
    apply h₂
    rw [hval,neg_one_smul] at he
    have he' := congrArg imaginaryQuaternion he
    have hn : imaginaryQuaternion (-imaginaryVector (axis p)) = -axis p := by
      have h := axis_re_zero p hp
      apply QuaternionAlgebra.ext <;> simp [imaginaryQuaternion,imaginaryVector,h]
    rw [hn,imaginaryQuaternion_vector _ (axis_re_zero q hq)] at he'
    exact he'.symm

lemma axis_in_adjoint_range (p : Fin 6 → Fin 3 → H) (r : Fin 3) (b : Fin 6) :
    imaginaryVector (axis (p b r)) ∈ (axisMap p r).adjoint.range := by
  refine ⟨EuclideanSpace.basisFun (Fin 6) ℝ b,?_⟩
  apply ext_inner_left ℝ
  intro v
  rw [LinearMap.adjoint_inner_right]
  calc
    ⟪axisMap p r v,EuclideanSpace.basisFun (Fin 6) ℝ b⟫_ℝ =
        ⟪EuclideanSpace.basisFun (Fin 6) ℝ b,axisMap p r v⟫_ℝ := real_inner_comm _ _
    _ = ⟪imaginaryVector (axis (p b r)), v⟫_ℝ := by
      rw [EuclideanSpace.basisFun_inner,axis_map_apply]
    _ = ⟪v,imaginaryVector (axis (p b r))⟫_ℝ := real_inner_comm _ _

theorem axis_range_rank_at_least_two (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r))
    (r : Fin 3) : 2≤Module.finrank ℝ (axisRange p r) := by
  obtain ⟨b,h₁,h₂⟩ := every_axis_not_collinear p hunit hflat r
  let x := imaginaryVector (axis (p 0 r))
  let y := imaginaryVector (axis (p b r))
  have hx : x≠0 := by
    intro h
    have he := axis_vector_inner_self (p 0 r) (hunit 0 r)
    change ⟪x,x⟫_ℝ=1 at he
    simp [h] at he
  have hi : LinearIndependent ℝ ![x,y] :=
    (LinearIndependent.pair_iff' hx).2
      (axisVector_not_smul (p 0 r) (p b r) (hunit 0 r) (hunit b r) h₁ h₂)
  have hs : Submodule.span ℝ (Set.range ![x,y]) ≤ (axisMap p r).adjoint.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact axis_in_adjoint_range p r 0
    · exact axis_in_adjoint_range p r b
  have hc := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi,Fintype.card_fin,LinearMap.finrank_range_adjoint] at hc
  exact hc

theorem axis_range_rank_two (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r))
    (r : Fin 3) : Module.finrank ℝ (axisRange p r)=2 := by
  let R := axisRange p
  have h₀₁ : R 0 ⟂ R 1 := axis_ranges_ortho p hunit hflat _ _ (by decide)
  have h₀₂ : R 0 ⟂ R 2 := axis_ranges_ortho p hunit hflat _ _ (by decide)
  have h₁₂ : R 1 ⟂ R 2 := axis_ranges_ortho p hunit hflat _ _ (by decide)
  have hd₁ := Submodule.finrank_sup_add_finrank_inf_eq (R 0) (R 1)
  rw [h₀₁.disjoint.eq_bot,finrank_bot,add_zero] at hd₁
  have hsum : R 0 ⊔ R 1 ⟂ R 2 := Submodule.isOrtho_sup_left.mpr ⟨h₀₂,h₁₂⟩
  have hd₂ := Submodule.finrank_sup_add_finrank_inf_eq (R 0 ⊔ R 1) (R 2)
  rw [hsum.disjoint.eq_bot,finrank_bot,add_zero,hd₁] at hd₂
  have hb := Submodule.finrank_le (R 0 ⊔ R 1 ⊔ R 2)
  rw [finrank_euclideanSpace_fin] at hb
  have hl (r : Fin 3) : 2≤Module.finrank ℝ (R r) := axis_range_rank_at_least_two p hunit hflat r
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have e₀ : Module.finrank ℝ (R 0)=2 := by omega
  have e₁ : Module.finrank ℝ (R 1)=2 := by omega
  have e₂ : Module.finrank ℝ (R 2)=2 := by omega
  change Module.finrank ℝ (R r)=2
  fin_cases r
  · exact e₀
  · exact e₁
  · exact e₂

theorem common_axis_normal (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r))
    (r : Fin 3) :
    ∃ n : H, n ≠ 0 ∧ n.re=0 ∧ ∀ b, (star (axis (p b r)) * n).re=0 := by
  have hd := (axisMap p r).finrank_range_add_finrank_ker
  rw [show (axisMap p r).range = axisRange p r from rfl,
    axis_range_rank_two p hunit hflat r,finrank_euclideanSpace_fin] at hd
  have hn : (axisMap p r).ker ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hd
    omega
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨imaginaryQuaternion v,?_,rfl,?_⟩
  · intro he
    apply hz
    have h0 := congrArg (fun q : H => q.imI) he
    have h1 := congrArg (fun q : H => q.imJ) he
    have h2 := congrArg (fun q : H => q.imK) he
    change v 0 = 0 at h0
    change v 1 = 0 at h1
    change v 2 = 0 at h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro b
    have he := congrArg (fun w : SampleSpace => w b) (LinearMap.mem_ker.mp hv)
    simpa only [axis_map_apply,imaginaryVector_inner,PiLp.zero_apply] using he


end QuaternionMUB
