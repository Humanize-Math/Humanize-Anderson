import Critical.ClockQuarticDue

/-! Velocity and initial data for each retained path, with no hypothesis on its kinetic remainder. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix




theorem quartic_speed {G : KineticMatrix}
    (ho : b.p.Origin W φ L B) (hm : MovingProbes m)
    (hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hG : matrixCube G (1/8))
    (hu : 2*radiusTime t ≤ 1)
    (hz : ∀ y : ℝ, t < y → 2*Quartic.price*Mean.price μ₀ (r.velocity j t) y ≤
      threshold N (r.logRadius 0) t) (k : Grid 4) :
    |Quartic.rate r G k j t| ≤ threshold N (r.logRadius 0) t := by
  obtain ⟨Q,hQ,_,he⟩ := ho.reference j
  have h := r.inputs ho hj ht
  have hl := limited_velocity ho hj ht
  have hs := stationary_velocity ho hm hj ht
  have hr := real_field ho hj ht
  have hv := Force.Mean.velocity_real h hQ he hr
  have hh (l) : TwoLoop.Physical.Projection.mode μ₀ (r.velocity j t) (-l) = TwoLoop.Physical.Projection.mode μ₀ (r.velocity j t) l := by
    apply integral_congr_ae
    filter_upwards with z
    change (⟪torusOperatorMode 1 (-l),r.velocity j t z (torusOperatorMode 1 (-l))⟫_ℂ).re =
      (⟪torusOperatorMode 1 l,r.velocity j t z (torusOperatorMode 1 l)⟫_ℂ).re
    rw [← unitTorusL2Conjugation_mode,← hv,inner_unitTorusL2Conjugation,Complex.conj_re]
  obtain ⟨y,hy,hy'⟩ := exists_between (show radiusTime t < 2*radiusTime t by
    linarith only [Mass.pos t])
  let x := Real.log (Real.sqrt y)
  have hy₀ := (Mass.pos t).trans hy
  have hx : radiusTime x = y := by
    unfold x
    rw [radiusTime,Real.exp_log (Real.sqrt_pos.mpr hy₀),Real.sq_sqrt hy₀.le]
  have hxt : t < x := by
    rw [← hx] at hy
    exact Real.exp_lt_exp.mp (lt_of_not_ge fun h' => not_le.mpr hy
      (pow_le_pow_left₀ (Real.exp_pos _).le h' 2))
  have hs' := Quartic.model_projected hl (hs x) (Force.Mean.velocity_symm h)
  have hc := wilsonRelativeZeroMass_continuous (peeling x) (Mean.first_cont μ₀ x hl)
  exact (hs'.price_bound hc hh hG (hx.le.trans hy'.le) ((hx.le.trans hy'.le).trans hu) k).trans
    (hz x hxt)

theorem PeelControl.quartic_rate (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        ∀ {G : KineticMatrix}, matrixCube G (1/8) → ∀ k,
          |Quartic.state r G k j t| ≤ 1/2000000000000 ∧
          |Quartic.rate r G k j t| ≤ threshold N (r.logRadius 0) t := by
  obtain ⟨C,hC,hc⟩ := Mean.transport
  have hp := Quartic.price_pos
  filter_upwards [quartic_due (scope:=scope) h hb d (by positivity : 0 ≤ 2*Quartic.price),
    quartic_due (scope:=scope) h hb d (by positivity : 0 ≤ 2*Quartic.price*C),
    WickPrefix.radius (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta,
    eventually_ge_atTop (2:ℝ)] with N hm hd hr hN
  intro b ha hv r j hj t ht G hG k
  subst N
  have ho := hv.1.origin
  obtain ⟨h₀,hπ,hu⟩ := hr b rfl ho r j hj t ht
  have ht' : 2*radiusTime t ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ zero_lt_two]
    exact hu.trans (by rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two hN)
  have ht₀ := Mass.pos t
  have hi := r.inputs ho hj ht
  have hl := Mean.PairPath.input_limited hi 1
  have hs := r.stationary ho d.moving hj ht
  constructor
  · have hh := Quartic.model_projected hl hs hi.symm
    have hc' := wilsonRelativeZeroMass_continuous (peeling t) (Mean.first_cont μ₀ t hl)
    exact (hh.price_bound hc' (even_mode ho hj ht) hG (by linarith only [ht₀]
      : radiusTime t ≤ 2*radiusTime t) (by linarith only [ht',ht₀]) k).trans
        (hm b rfl hv r j hj t ht).1
  refine quartic_speed ho d.moving hj ht hG ht' ?_ k
  intro y hy
  obtain ⟨Q,hQ,_,he⟩ := ho.reference j
  have hx := hc hQ he hy (Real.exp_le_one_iff.mpr h₀.le) hπ hi (real_field ho hj ht) hs
    (stationary_velocity ho d.moving hj ht t) (limited_velocity ho hj ht)
  have hh := (hd b rfl hv r j hj t ht).2 y hy
  rw [mul_assoc (2*Quartic.price)] at hh
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans hh

end Critical.Shield.Method
