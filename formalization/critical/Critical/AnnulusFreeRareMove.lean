import Critical.AnnulusFreeCheckedArcs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance whirlRareMoveedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)


local instance whirlRareMoveVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open FreeSum
local notation "c₁" => 256*(1+|M|)

variable {d}

theorem Registered.moved_actual (u : d.Registered X j g H C)
    {M' : ℝ} (hp : SamplingBudget β N θ C) (hm : 0 ≤ H) (hrg : Regime M' N θ)
    (hj : j < endIndex) (x : PT) :
    eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (d.propagationCost X j g + reserve N H) := by
  letI := d.slice_pos hj
  let b := hp.kernel.2
  let v := d.exactView hj b
  have hy := u b hj x
  have hv := ((v.touch x).continuous.comp_aestronglyMeasurable
    (d.rowSample_meas hj hrg X)).norm.aemeasurable
  have hd : d.rowDen hj ≠ 0 :=
    abs_pos.mp ((Real.exp_pos _).trans_le
      ((s.scheduled d.fit d.small hj.le).denominator_lower h₀))
  have hn := hp.shifted.1
  have hres : 0 ≤ reserve N H := by unfold reserve; positivity
  have hr := add_nonneg (d.reading_nonnegative X j hj.le).1 (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have hc := hy.test hp.price hp.size hp.shifted (hp.kernel.1 (d.slice_order hj)) hr hd
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k y)
    (ae_restrict_of_ae (d.direction_integrable hj X)) hv
  have hh : (N^θ)^(1/8:ℝ) * (N^θ)⁻¹ ≤ 1 := by
    have hb : 1 ≤ N^θ := by linarith only [b.separated]
    rw [← div_eq_mul_inv,div_le_one (zero_lt_one.trans_le hb)]
    exact (Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have he := mul_le_mul_of_nonneg_right hh hres
  refine le_trans (eLpNorm_congr_ae ?_).le (hc.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [d.moved_integral hj b X x]
    filter_upwards [ae_restrict_of_ae (d.current_integral hj X),d.readRoot_eq hj hrg X] with z hz hy
    change v.paired x (d.remainingKernel hj X) z =
      v.touch x (d.readRoot hj.le X z + ∫ t, d.rowTest hj.le z (d.stepDirection hj X z t))
    rw [hy,← hz,v.touch_test]
    rfl
  · rw [abs_neg]
    unfold propagationCost
    linarith only [he]

private theorem projected_registered (hpj : d.ProjectedRows X j g H)
    (hcj : d.AdmissibleClips X j H)
    (hreg : Regime C N θ) (hmv : MovingProbes m) (hr : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ allowance N θ)
    (hg : 0 < g) (hq₀ : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (ht : 0 < θ) (hu : θ ≤ 1/100000000) (hD : (load₀).D j X ≤ H)
    (hden : ∀ hj : j < endIndex, g/4 ≤ |d.rowDen hj|)
    (hcal : ∀ hj : j < endIndex, d.Calibrated hj.le)
    (hfund : d.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N)
    (hp : SamplingBudget β N θ (c₁)) (hprev : d.SavedWindows X j H)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (he : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A))) :
    d.Registered X j g H (c₁) := by
  intro hc hj x
  letI := d.slice_pos hj
  have hn' := hp.shifted.1
  have hres : 0 ≤ reserve N H := by unfold reserve; positivity
  have hR := add_nonneg (d.reading_nonnegative X j hj.le).1
    (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have hw' : (ord:ℝ)*(d.exactView hj hc).w ≤ 2*Real.exp 1*N^θ := by
    change (ord:ℝ)*rad (j+1) ≤ 2*Real.exp 1*N^θ
    rw [mul_comm,←div_inv_eq_mul,inv_order hj]
    exact (d.fit.ratio hj).2
  have he' := (d.exactView hj hc).envelope_limit hn hu hp.price hw'
  have hl' := (d.exactView hj hc).envelope_small hn hu hp.price hw'
  have hlarge := (hp.kernel.1 (d.slice_order hj)).large
  filter_upwards [hprev.with_projection hcj hmv hj hc hreg hfund.1 hn hh hu hlarge hq hr hs hhi hv he hl',hpj hc hj,d.row_identities hj X (d.fit.positive.le.trans d.fit.low)] with t hpaid hraw h₀'
  obtain ⟨H₁,hm₁,hh₁,hE₁⟩ := d.row_collar hj X t hq.scale
  obtain ⟨b,hY,hT,hB,h₁,hℓ⟩ := hraw H₁ hm₁ hh₁
  have hv₀ := d.row_screened hj X t hq.scale b hB hT hm₁ hh₁ hE₁
  have hc' := hp.kernel.1 (d.slice_order hj)
  have hi := d.genuine hr hs hj hn hh hv hq hw t
  have hsignal := hi.signal.set_price (div_nonneg hi.signal.nn (by norm_num : (0:ℝ) ≤ 8))
    (fun i => (d.signal_price hr hs hj hn hh hv t i).mono (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hq.room_eighth hR))
  obtain ⟨Y,hY',hΔ,hcost⟩ := hpaid hsignal
  let h := h₁.data x hv₀ (zero_le_one.trans hq.low) hg hq₀
    hc'.distance hp.price hlarge hR
    (d.rowBackground_entry hj.le) (d.rowDirection_entry hj.le X) (d.rowTest_entry hj.le)
    (by rw [hY]; exact hsignal) Y hY' (by rw [hY]; exact hΔ) (by rw [hℓ]; exact hcost)
    (d.centeredCurrent_zero hj.le X hfund.1 hfund.2.1 hfund.2.2)
    (fun k => even_matrix (h₀).data.G k) (by
      filter_upwards [d.row_real hj hreg X,d.readRoot_eq hj hreg X] with z hz hy
      rw [hy]
      exact hz _)
  have hi₀ := h₀' b hY hT
  have hc₀ : Integrable (fun z => d.rowFunctional hj.le z b.constantMode) (ν₀) ∧
      d.rowDen hj = ∫ z, d.rowFunctional hj.le z b.constantMode ∂ν₀ := by
    rw [d.cubic_direction hj t b hB]
    exact d.uniform_integral hj (hcal hj)
  have hc₁ := d.centeredCurrent_integral hj.le X hfund.1 hfund.2.1 hfund.2.2
  have he : b.Supplied (OffBall.regions W).completed t N θ (c₁)
      ((load₀).D j X + reserve N H/2) (localCap N θ) (d.rowNoise hj t) :=
    ⟨by rw [hY]; exact hi.signal,hi.noise,hi.positive,hi.cost,
      by rw [hB]; exact hi.unit,by rw [hT]; exact hi.primitive⟩
  have hres' : reserve N H ≤ H := by
    have hu' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hp.price.positive]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn]) (by norm_num)
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hh,hh]
  have hR' : (load₀).D j X + reserve N H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have he'' := scaled_fee hn hh (d.exactView hj hc).envelope_nn he'
  refine ⟨b,hY,hT,hB,⟨(h.readings hi₀ hc₀ hc₁ he hn ht hu hR hR' (hden hj) he'').install (hp.kernel.1 (d.slice_order hj)) hR ?_ ?_⟩⟩
  · exact fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k y
  · exact fun k y => move_upper (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k y

open Even.Pieces

theorem PointRows.moved_actual (p : d.PointRows X j g H)
    (he : d.Preserved) (hclip : d.AdmissibleClips X j H)
    (hreg : Regime C N θ) (hmv : MovingProbes m)
    (hr : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ allowance N θ)
    (hg : 0 < g) (hD : (load₀).D j X ≤ H)
    (hfund : d.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N) 
    (hM : 1 ≤ M) (hθ : θ ≤ 1/100000000)
    (hp₀ : SamplingBudget β N θ (c₁))
    (hθ₀ : 0 < θ) (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (hd₀ : ∀ hj : j < endIndex, g/4 ≤ |d.rowDen hj|) 
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hrare : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hj : j < endIndex) (hnear : d.NearReports hj X H)
    (hcal : d.Calibrated hj.le) (x : PT) :
    eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (d.propagationCost X j g + reserve N H) := by
  have hm := zero_lt_one.trans_le hM
  have h' := (d.point_to_measured hreg hm hq p).material hm hq
  have hp := h'.projected hmv he (zero_le_one.trans hq.low) hg.le
  have hpair := d.save_pairs hj X hθ hq hM hh hnear
  exact (projected_registered hp hclip hreg hmv hr hs hn hh hv hq hw hg hk hθ₀ hθ hD hd₀
    (fun _ => hcal) hfund hp₀ hpair hhi hrare).moved_actual hp₀ hh hreg hj x

theorem TrackRows.moved_actual (p : d.TrackRows X j g H)
    (he : d.Preserved) (hclip : d.AdmissibleClips X j H)
    (hreg : Regime C N θ) (hmv : MovingProbes m)
    (hr : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ allowance N θ)
    (hg : 0 < g) (ha : 1 ≤ g*A) (hu : θ ≤ 1) (hD : (load₀).D j X ≤ H)
    (hfund : d.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N) (h₁ : Reading.report_bound.choose ≤ N) (hl : 100 ≤ Real.log N)
    (hM : 1 ≤ M) (ht : g ≤ 1) (hθ : θ ≤ 1/100000000)
    (hp₀ : SamplingBudget β N θ (c₁))
    (hθ₀ : 0 < θ) (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (hd₀ : ∀ hj : j < endIndex, g/4 ≤ |d.rowDen hj|) (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hrare : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hj : j < endIndex) (hnear : d.NearReports hj X H)
    (hcal : d.Calibrated hj.le) (x : PT) :
    eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (d.propagationCost X j g + reserve N H) := by
  have hp' := p.point hr hs hn hh hv hq hw hg ha hu hD hfund.1 h₁ hl ht hM hθ hp₀ hθ₀ hk hd₀ hσ hτ
    hreg hmv hhi hrare (fun _ => hnear)
  exact hp'.moved_actual he hclip hreg hmv hr hs hn hh hv hq hw hg hD hfund hM hθ hp₀
    hθ₀ hk hd₀ hhi hrare hj hnear hcal x

end Board
end Gauge
end Critical.Shield.Method.Vary
