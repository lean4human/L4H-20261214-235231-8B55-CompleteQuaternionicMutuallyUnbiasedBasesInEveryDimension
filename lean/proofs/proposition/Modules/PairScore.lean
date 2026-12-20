import CorrelationTriangle

open scoped Quaternion

namespace QuaternionMUB

theorem pair_score_lower_bound (x y z : ℝ)
    (hx : x^2≤1) (hy : y^2≤1) (hz : z^2≤1)
    (hp : 0≤triangleDiscriminant ((1+x)*(1+y)) ((1+y)*(1+z)) ((1+z)*(1+x)))
    (hm : 0≤triangleDiscriminant ((1-x)*(1-y)) ((1-y)*(1-z)) ((1-z)*(1-x))) :
    -(1/2:ℝ) ≤ x*y+y*z+z*x := by
  let s := x+y+z
  let p := x*y+y*z+z*x
  let q := x*y*z
  have hd :
      triangleDiscriminant ((1+x)*(1+y)) ((1+y)*(1+z)) ((1+z)*(1+x)) +
      triangleDiscriminant ((1-x)*(1-y)) ((1-y)*(1-z)) ((1-z)*(1-x)) =
        2*(3+6*p-p^2+4*s*q) := by
    dsimp [s,p,q,triangleDiscriminant]
    ring
  have hb (a b c : ℝ) (hab : 0≤a*b) (hc : c^2≤1) :
      0 ≤ (1+(a*b+b*c+c*a))^2 - 4*(a+b+c)*(a*b*c) := by
    have he :
        (1+(a*b+b*c+c*a))^2 - 4*(a+b+c)*(a*b*c) =
          (1+(a*b+b*c+c*a)-2*a*b)^2+4*(a*b)*(1-c^2) := by ring
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hab) (sub_nonneg.mpr hc))
  have hsign : 0≤x*y ∨ 0≤y*z ∨ 0≤z*x := by
    rcases le_total 0 x with hₓ | hₓ <;> rcases le_total 0 y with hᵧ | hᵧ
    · exact Or.inl (mul_nonneg hₓ hᵧ)
    · rcases le_total 0 z with h_z | h_z
      · exact Or.inr (Or.inr (mul_nonneg h_z hₓ))
      · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hᵧ h_z))
    · rcases le_total 0 z with h_z | h_z
      · exact Or.inr (Or.inl (mul_nonneg hᵧ h_z))
      · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos h_z hₓ))
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hₓ hᵧ)
  have hc : 0≤(1+p)^2-4*s*q := by
    rcases hsign with hxy | hyz | hzx
    · exact hb x y z hxy hz
    · convert hb y z x hyz hx using 1
      dsimp [s,p,q]
      ring
    · convert hb z x y hzx hy using 1
      dsimp [s,p,q]
      ring
  change -(1/2:ℝ) ≤ p
  nlinarith only [add_nonneg hp hm,hd,hc]

def phaseAxisOverlap (p : Fin 6 → Fin 3 → H) (r : Fin 3) (b d : Fin 6) : ℝ :=
  (star (axis (p b r)) * axis (p d r)).re

private lemma axis_iPlane (c d : ℝ) (hu : c^2+d^2=1) : axis (iPlane c d)=qI := by
  apply QuaternionAlgebra.ext <;> simp [axis,iPlane,qI] <;> nlinarith only [hu]

private lemma axis_mul (p q : H) : axis (p*q)=p*axis q*star p := by
  simp only [axis,star_mul,mul_assoc]

lemma phaseAxisOverlap_eq (a u c v : Fin 6 → Fin 3 → ℝ)
    (hu : ∀ b r, (a b r)^2+(u b r)^2=1 ∧ (c b r)^2+(v b r)^2=1)
    (r : Fin 3) (b d : Fin 6) :
    phaseAxisOverlap (fun k s => jPlane (a k s) (u k s)*iPlane (c k s) (v k s)) r b d =
      2*(a b r*a d r+u b r*u d r)^2-1 := by
  unfold phaseAxisOverlap
  simp only [axis_mul,axis_iPlane _ _ (hu _ _).2]
  have he (x y w z : ℝ) (h₁ : x^2+y^2=1) (h₂ : w^2+z^2=1) :
      (star (jPlane x y*qI*star (jPlane x y)) *
        (jPlane w z*qI*star (jPlane w z))).re = 2*(x*w+y*z)^2-1 := by
    simp [jPlane,qI]
    linear_combination -((w^2+z^2)*h₁+h₂)
  exact he _ _ _ _ (hu b r).1 (hu d r).1

theorem torus_pair_score_bound (a u c v : Fin 6 → Fin 3 → ℝ)
    (hu : ∀ b r, (a b r)^2+(u b r)^2=1 ∧ (c b r)^2+(v b r)^2=1)
    (hf : ∀ b d, b≠d → Flat (fun r =>
      star (jPlane (a b r) (u b r) * iPlane (c b r) (v b r)) *
        (jPlane (a d r) (u d r) * iPlane (c d r) (v d r))))
    (b d : Fin 6) (hbd : b≠d) :
    let p (k : Fin 6) (s : Fin 3) := jPlane (a k s) (u k s)*iPlane (c k s) (v k s)
    let x (r : Fin 3) := phaseAxisOverlap p r b d
    (-(1/2:ℝ) ≤ x 0*x 1+x 1*x 2+x 2*x 0) := by
  let x (r : Fin 3) := phaseAxisOverlap
    (fun k s => jPlane (a k s) (u k s)*iPlane (c k s) (v k s)) r b d
  let A (r : Fin 3) := (a b r*a d r+u b r*u d r)^2
  let B (r : Fin 3) := (a b r*u d r-u b r*a d r)^2
  have hA (r : Fin 3) : x r=2*A r-1 := phaseAxisOverlap_eq a u c v hu r b d
  have hAB (r : Fin 3) : A r+B r=1 := by
    dsimp [A,B]
    calc
      _ = ((a b r)^2+(u b r)^2)*((a d r)^2+(u d r)^2) := by ring
      _ = 1 := by rw [(hu b r).1,(hu d r).1,mul_one]
  have hB (r : Fin 3) : 1-x r=2*B r := by linarith only [hA r,hAB r]
  have hx (r : Fin 3) : (x r)^2≤1 := by
    have ha : 0≤A r := sq_nonneg _
    have hb : 0≤B r := sq_nonneg _
    have h₁ : 0≤1+x r := by linarith only [ha,hA r]
    have h₂ : 0≤1-x r := by linarith only [hb,hB r]
    nlinarith only [mul_nonneg h₁ h₂]
  have hcor := (flat_iff_correlation _).mp (hf b d hbd)
  have hparts (r : Fin 3) := relative_plane_parts
    (a b r) (u b r) (c b r) (v b r) (a d r) (u d r) (c d r) (v d r)
  simp only [(hparts 0).1,(hparts 1).1,(hparts 2).1,
    (hparts 0).2,(hparts 1).2,(hparts 2).2] at hcor
  obtain ⟨hp,hm⟩ := torus_pair_magnitude_constraints a u c v b d (fun k r => (hu k r).2) hcor
  change 0≤triangleDiscriminant (A 0*A 1) (A 1*A 2) (A 2*A 0) at hp
  change 0≤triangleDiscriminant (B 0*B 1) (B 1*B 2) (B 2*B 0) at hm
  have hplus (r : Fin 3) : 1+x r=2*A r := by linarith only [hA r]
  apply pair_score_lower_bound (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)
  · simp only [hplus]
    convert mul_nonneg (show (0:ℝ)≤16 by norm_num) hp using 1 <;>
      unfold triangleDiscriminant <;> ring
  · simp only [hB]
    convert mul_nonneg (show (0:ℝ)≤16 by norm_num) hm using 1 <;>
      unfold triangleDiscriminant <;> ring


end QuaternionMUB
