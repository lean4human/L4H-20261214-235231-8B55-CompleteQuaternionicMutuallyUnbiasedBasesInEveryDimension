import PlanarFactors

open scoped Quaternion

namespace QuaternionMUB

private lemma unit_imaginary_square (n : H) (hn : n.re=0) (hu : modulusSq n=1) :
    n*n = -1 := by
  have he : n.re^2+n.imI^2+n.imJ^2+n.imK^2=1 := hu
  apply QuaternionAlgebra.ext <;> simp [hn]
  · nlinarith only [he,hn]
  all_goals ring

private lemma conjugate_j (n : H) (hn : n.re=0) (hu : modulusSq n=1) :
    ∃ q : H, modulusSq q=1 ∧ n=q*qJ*star q := by
  let w := n+qJ
  by_cases hz : w=0
  · have he : n= -qJ := eq_neg_of_add_eq_zero_left hz
    refine ⟨qI, by norm_num [qI,modulusSq],?_⟩
    rw [he]
    apply QuaternionAlgebra.ext <;> norm_num [qI,qJ]
  let q := (Real.sqrt (modulusSq w))⁻¹ • w
  have hq : modulusSq q=1 := scale_unit w hz
  have hj : qJ*qJ=(-1:H) := by
    apply QuaternionAlgebra.ext <;> norm_num [qJ]
  have hw : n*w=w*qJ := by
    dsimp [w]
    rw [mul_add,add_mul,unit_imaginary_square n hn hu,hj,add_comm]
  have hcomm : n*q=q*qJ := by dsimp only [q]; rw [mul_smul_comm,smul_mul_assoc,hw]
  exact ⟨q,hq,by rw [← hcomm,mul_assoc,mul_star_unit q hq,mul_one]⟩

private lemma axis_j_normalize (p n : H) (hn : n≠0) (hre : n.re=0)
    (hdot : (star (axis p)*n).re=0) :
    ∃ q : H, modulusSq q=1 ∧ n=(Real.sqrt (modulusSq n)) • (q*qJ*star q) ∧
      (axis (star q*p)).imJ=0 := by
  let t := Real.sqrt (modulusSq n)
  have ht : t≠0 := by
    have hnorm : Quaternion.normSq n ≠ 0 := fun he => hn (Quaternion.normSq_eq_zero.mp he)
    have hne : modulusSq n ≠ 0 := by
      simpa only [Quaternion.normSq_def', modulusSq] using hnorm
    exact ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne (by unfold modulusSq; positivity) hne.symm))
  let z := t⁻¹ • n
  have hz : modulusSq z=1 := scale_unit n hn
  have hzr : z.re=0 := by simp [z,hre]
  obtain ⟨q,hqu,hq⟩ := conjugate_j z hzr hz
  have hn' : n=t • (q*qJ*star q) := by
    rw [← hq]
    change n=t • (t⁻¹ • n)
    rw [smul_smul,mul_inv_cancel₀ ht,one_smul]
  have hd : (star (axis p)*z).re=0 := by
    change (star (axis p)*(t⁻¹ • n)).re=0
    rw [mul_smul_comm]
    change t⁻¹ * (star (axis p)*n).re=0
    rw [hdot,mul_zero]
  refine ⟨q,hqu,hn',?_⟩
  have he : star (axis (star q*p))*qJ = star q*(star (axis p)*z)*q := by
    rw [hq]
    simp only [axis,star_mul,star_star,mul_assoc,star_mul_unit q hqu,mul_one]
  have hzero := (congrArg (fun w : H => w.re) he).trans
    ((re_conjugate_star q (star (axis p)*z) hqu).trans hd)
  simpa [qJ] using hzero

theorem phase_family_planar_normal_form (p : Fin 6 → Fin 3 → H)
    (hu : ∀ b r, modulusSq (p b r)=1)
    (hf : ∀ b c, b≠c → Flat (fun r => star (p b r)*p c r)) :
    ∃ q : Fin 3 → H, (∀ r, modulusSq (q r)=1) ∧
      ∀ b r, ∃ a u c v : ℝ, a^2+u^2=1 ∧ c^2+v^2=1 ∧
        p b r=q r*(jPlane a u*iPlane c v) := by
  classical
  choose n hn hre hdot using common_axis_normal p hu hf
  have hall (r : Fin 3) :
      ∃ q : H, modulusSq q=1 ∧ ∀ b, (axis (star q*p b r)).imJ=0 := by
    obtain ⟨q,hq,he,_⟩ := axis_j_normalize (p 0 r) (n r) (hn r) (hre r) (hdot r 0)
    refine ⟨q,hq,fun b => ?_⟩
    have he' : star (axis (star q*p b r))*qJ = star q*(star (axis (p b r))*(q*qJ*star q))*q := by
      simp only [axis,star_mul,star_star,mul_assoc,star_mul_unit q hq,mul_one]
    have hpos : 0 < Real.sqrt (modulusSq (n r)) := by
      have hnn : Quaternion.normSq (n r) ≠ 0 := fun h => hn r (Quaternion.normSq_eq_zero.mp h)
      have hne : modulusSq (n r) ≠ 0 := by
        simpa only [Quaternion.normSq_def', modulusSq] using hnn
      apply Real.sqrt_pos.2
      exact lt_of_le_of_ne (by unfold modulusSq; positivity) hne.symm
    have hd := hdot r b
    rw [he,mul_smul_comm] at hd
    change Real.sqrt (modulusSq (n r))*(star (axis (p b r))*(q*qJ*star q)).re=0 at hd
    have hzero := (mul_eq_zero.mp hd).resolve_left hpos.ne'
    have heq := (congrArg (fun w : H => w.re) he').trans
      ((re_conjugate_star q _ hq).trans hzero)
    simpa [qJ] using heq
  choose q hq hplanar using hall
  refine ⟨q,hq,fun b r => ?_⟩
  have hunit : modulusSq (star (q r)*p b r)=1 := by
    simp [modulusSq_mul,modulusSq_star,hq,hu]
  obtain ⟨a,u,c,v,ha,hc,he⟩ := factor_unit_quaternion_in_axis_plane _ hunit (hplanar r b)
  exact ⟨a,u,c,v,ha,hc,by rw [← he,← mul_assoc,mul_star_unit _ (hq r),one_mul]⟩


end QuaternionMUB
