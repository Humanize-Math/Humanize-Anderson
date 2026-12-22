import Critical.JointOffTriple

/-! Locality of the anisotropic nonlinear source. The comparison ball
is recentered at the first heat variable. This allows either of the
other two integration variables to fall outside the matching region. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {b w A D H R : ℝ} {M : Test} {x y z : UnitTorus}
  {j : ℕ} {F : Tape j → Test} {s t : Tape j}

theorem edge_le_one (hb : 0 < b) (hw : 0 < w) (x y : UnitTorus) : edge b w x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
    (div_nonneg dist_nonneg hw.le))

theorem Local.edges (h : Local F w H b) (s : Tape j) (x y : UnitTorus) :
    |F s (x,y)| ≤ H*w⁻¹^6*edge b w x y := by
  simpa only [edge,neg_mul] using h.decay s x y

theorem small_radius (hR : 0 ≤ R) : R/(32*Real.pi) ≤ R/2 :=
  div_le_div_of_nonneg_left hR zero_lt_two (by linarith only [Real.two_le_pi])

theorem Local.recenter (h : Local F w H b) (hb : 0 < b) (hw : 0 < w) (hh : 0 ≤ H)
    (hR : 0 ≤ R) (hx : dist x z ≤ R/(32*Real.pi))
    (hm : ∀ i, ∀ q ∈ testing R z, (s i q).re = (t i q).re)
    (u v : UnitTorus) (hu : dist u x ≤ R/2/(32*Real.pi))
    (hv : dist v x ≤ R/2/(32*Real.pi)) :
    |F s (u,v)-F t (u,v)| ≤ (2*H*Real.exp b)*w⁻¹^6*Real.exp (-b*(R/2/(32*Real.pi)/w)) := by
  have he : 1 ≤ Real.exp b := Real.one_le_exp hb.le
  by_cases h₁ : w ≤ R/2/(32*Real.pi)
  · have hh' : H ≤ 2*H*Real.exp b :=
      (by linarith only [hh] : H ≤ 2*H).trans (le_mul_of_one_le_right (by positivity) he)
    have h' (i) (q : UnitTorus) (hq : q ∈ testing (R/2) x) : (s i q).re = (t i q).re := by
      apply hm i q
      change dist q x ≤ R/2 at hq
      change dist q z ≤ R
      linarith only [dist_triangle q x z,hq,hx,small_radius hR]
    refine (h.near _ h₁ _ s t h' u v hu hv).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hh' (by positivity)) (Real.exp_le_exp.mpr ?_)
      (by positivity) (by positivity))
    rw [neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((small_radius (by positivity : 0 ≤ R/2)).trans (half_le_self (by positivity : 0 ≤ R/2))) hw.le) hb.le
  · have h₂ (a : Tape j) : |F a (u,v)| ≤ H*w⁻¹^6 :=
      (h.edges a _ _).trans (mul_le_of_le_one_right (by positivity) (edge_le_one hb hw u v))
    have h₃ : R/2/(32*Real.pi)/w ≤ 1 := (div_le_one hw).mpr (le_of_not_ge h₁)
    have h₄ : 1 ≤ Real.exp b*Real.exp (-b*(R/2/(32*Real.pi)/w)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left h₃ hb.le])
    exact ((abs_sub _ _).trans (add_le_add (h₂ s) (h₂ t))).trans
      ((le_mul_of_one_le_right (by positivity) h₄).trans_eq (by ring))

theorem triple_near (hb : 0 < b) (hw : 0 < w) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (ha : edgeBound (b/2) A) (hm : Link M w D b) (h : Local F w H b)
    (hR : 0 ≤ R) (hx : dist x z ≤ R/(32*Real.pi))
    (he : ∀ i, ∀ q ∈ testing R z, (s i q).re = (t i q).re) (y : UnitTorus) :
    |triple M (F s) (x,y) - triple M (F t) (x,y)| ≤
      4*(2*H*Real.exp b)^2*D*A^2*w⁻¹^6*Real.exp (-(b/(256*Real.pi)*(R/w))) := by
  let r := R/2/(32*Real.pi)
  let C := (2*H*Real.exp b)*w⁻¹^6
  let S := (4*C^2*(D*w⁻¹^2))*Real.exp (-b*(r/(4*w)))
  have hC : 0 ≤ C := by unfold C; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hD (a : Tape j) (u v : UnitTorus) :
      |F a (u,v)| ≤ C*Real.exp (-b*(dist u v/w)) := by
    refine (h.edges a u v).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact mul_le_mul_of_nonneg_right ((by linarith only [hh] : H ≤ 2*H).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hb.le))) (by positivity)
  have hr : 0 ≤ r := by unfold r; positivity
  change |(∫ p, integrand (F s) M (x,y) p ∂haar) -
      ∫ p, integrand (F t) M (x,y) p ∂haar| ≤ _
  have hs := integrand_int (F s) M (x,y)
  have ht := integrand_int (F t) M (x,y)
  rw [← integral_sub hs ht]
  refine (integrate_edges (x := x) (y := y) ha hw hS (hs.sub ht) ?_).trans_eq ?_
  · intro u v
    have hc := h.recenter hb hw hh hR hx he
    have hd' := nonlinearLocalTripleProduct_abs_sub_le hw hr hb hC
      (by positivity : 0 ≤ D*w⁻¹^2)
      (fun p q => F s (p,q)) (fun p q => F t (p,q)) (fun p q => F s (p,q))
      (fun p q => F t (p,q)) (fun p q => M (p,q)) x
      (hD s) (hD t) (hD s) (hD t) hm hc hc x u v y (by rw [dist_self]; positivity)
    refine hd'.trans (mul_le_mul_of_nonneg_left ?_ hS)
    rw [edge,edge,dist_comm y v]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_nonneg _)
      (edge_le_one (half_pos hb) hw u v)) (Real.exp_nonneg _)
  · have he' : -b*(r/(4*w)) = -(b/(256*Real.pi)*(R/w)) := by unfold r; ring
    unfold S C
    rw [he']
    field_simp
    ring

end Critical.Shield.Alarm.OffBall.Source
