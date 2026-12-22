import Critical.StayModes
import Critical.StayMoment
import Critical.StayRate
import Critical.StayCorrector

/-! The two physical correctors are tested at each wave in one common
low-frequency box. The residual is evaluated on the Fourier domain and
only its component errors are given moment bounds. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Filter Topology Stay
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (d : Modes.Sample Ω)
  (R : Ω → UnitTorusOperator) (f : UnitTorusL2) (S g K : ℝ) (k : Grid 4)

structure Wave where
  c : Ω → Corrector
  vector : ∀ x, ((c x).u:UnitTorusL2) = torusOperatorMode 1 k
  operator : ∀ x u, (c x).H u = (S:ℂ) • d.A x u
  mean : ∀ᵐ x ∂(Q : Measure Ω), 2*g^2 + |(c x).eig0| + |(c x).z| ≤ |(c x).μ|
  total : ∀ᵐ x ∂(Q : Measure Ω), ‖(c x).M‖ + |(c x).ω| ≤ K*g^(29/16:ℝ)
  mp : Measurable (fun x => ((c x).p:UnitTorusL2))
  mr : Measurable (fun x => (c x).residual)
  first : Second (Q : Measure Ω) (fun x => (c x).p₁) (K*g^(7/4:ℝ))
  second : Second (Q : Measure Ω) (fun x => (c x).p₂) (K*g^(7/4:ℝ))
  tail : Second (Q : Measure Ω) (fun x => (c x).tail) (K*g^(43/8:ℝ))
  product : Second (Q : Measure Ω) (fun x => (c x).product) (K*g^(43/8:ℝ))

structure Interior where
  time : ℝ
  pos : 0 < time
  small : time ≤ g^4
  J : Finset (Grid 4)
  high : ∀ k ∉ J, g⁻¹ ≤ 1 + frequency k
  waves : ∀ k : J, Wave Q d time g K k
  lift : |M Q (realEntry R f) - M Q (contactEntry d (g^(5/4:ℝ)) f)| ≤ K*g^(1/4:ℝ)

variable {Q d R f S g K k}

theorem Wave.near (h : Wave Q d S g K k) :
    Second (Q : Measure Ω) (fun x => torusOperatorMode 1 k - ((h.c x).p:UnitTorusL2))
      (4*K*g^(7/4:ℝ)) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  apply h.first.displacement h.second (measurable_const.sub h.mp)
  exact .of_forall fun x => by rw [← h.vector x]; exact (h.c x).displacement_sq

theorem Wave.error (h : Wave Q d S g K k) (hg : 0 < g) :
    Second (Q : Measure Ω) (fun x => waveError d S x (h.c x).p (h.c x).ω)
      (errorCost K*g^(43/8:ℝ)) := by
  have he : (fun x => waveError d S x (h.c x).p (h.c x).ω) =
      fun x => (h.c x).residual := by
    funext x
    rw [waveError,Corrector.residual,h.operator]
  rw [he]
  apply Second.residual hg h.first h.second h.tail h.product h.mr
  exact h.total.mono fun x hx => (h.c x).residual_sq_of_le hx

def contactCost (f : UnitTorusL2) (K : ℝ) :=
  K + (2*(weight f)^2 + 8*(weight f)^2*K) + (weight f)^2*errorCost K

theorem interior_small (hf : RealProbe f) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {d : Modes.Sample Ω} {R : Ω → UnitTorusOperator},
      Interior Q d R f g K → ResidualExit Q R f δ := by
  have hc : 0 ≤ errorCost K := by unfold errorCost; positivity
  filter_upwards [stay_rate f (contactCost f K) hδ,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with g hs hg hu
  change 0 < g at hg
  intro d R p
  let c (x : Ω) (j : p.J) := (p.waves j).c x
  have hp := Real.rpow_pos_of_pos hg (5/4:ℝ)
  refine contactExit d hf p.J (fun x j => (c x j).p) (fun x j => (c x j).ω) p.pos hp
    (sq_pos_of_pos hg) (inv_pos.mpr hg) p.high
    (by positivity : 0 ≤ 4*K*g^(7/4:ℝ)) (by positivity : 0 ≤ errorCost K*g^(43/8:ℝ)) ?_ ?_ ?_ ?_
  · exact ae_all_iff.mpr fun j => (p.waves j).mean.mono fun x hx => (c x j).omega_lower hx
  · exact fun j => ⟨(p.waves j).near.integrable,(p.waves j).near.bound⟩
  · exact fun j => ⟨((p.waves j).error hg).integrable,((p.waves j).error hg).bound⟩
  · have hh : K ≤ contactCost f K := by
      unfold contactCost
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    refine lt_of_le_of_lt (add_le_add (p.lift.trans
      (mul_le_mul_of_nonneg_right hh (by positivity))) le_rfl) (hs _ _ _ p.small ?_ ?_)
    · have h₀ : (weight f/(g⁻¹)^8)^2 ≤ (weight f)^2*g^(7/4:ℝ) := by
        rw [inv_pow,div_inv_eq_mul,mul_pow,← pow_mul,← Real.rpow_natCast g (8*2)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hg hu.le (by norm_num))
          (sq_nonneg _)
      unfold contactCost
      linarith only [h₀,mul_nonneg hK (Real.rpow_pos_of_pos hg (7/4:ℝ)).le,
        mul_nonneg (mul_nonneg (sq_nonneg (weight f)) hc) (Real.rpow_pos_of_pos hg (7/4:ℝ)).le]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Critical.Trajectory.FirstContact
