import PaperAlignment.SingleRecord
import PaperAlignment.CommonPowerRate

/-! Part II, §19. Transfer the smoothed entry bounds to a variance bound
for a change of measurement, including the last post-insertion face. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance singleRecordPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
variable {L c w : ℝ}

theorem record_power (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hprof : m.Profiles) :
    ∃ C A γ : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := recordContact W φ m p r h ht hp hd u
      let t := -u.s
      ∀ {x : Trajectory.Body}, ‖kinetic x‖ ≤ 1/8 → y.a.ω = matrixSymbol (G x) →
      ∀ p v : Reference y, v.G = G x → ∀ {d D T : ℝ}, 0 ≤ d → d ≤ 1 →
      (∀ i j, |G x i j - p.G i j| ≤ d) → 0 < T →
      Arc.Entries (supply P) 2 (peeling t) (Real.exp t) y.field D →
      variance (p.measureAt p.G 0 - v.measureAt v.G 0) (supply P) ≤
        C*T^8*d*D^2 + A*Real.exp (-(γ/2)*T) := by
  obtain ⟨A,γ,hA,hγ,h⟩ := record_fall W φ m L B hprof zero_lt_one le_rfl
  obtain ⟨U,hU,hu⟩ := cut_integral (μ := supply P) hγ
  obtain ⟨C,hC,hc⟩ := Arc.convolution
  refine ⟨loss β C,A*U,γ,by unfold loss variationCost; positivity,by positivity,hγ,?_⟩
  filter_upwards [h] with M hm
  intro b r H ht' hp hδ u y t x hx ha p v hv d D T hd hd' he hT hE
  have hw := Real.exp_pos t
  have hs : y.S = Real.exp t^2 := rfl
  have hM : 0 < M := b.i.length_pos.trans_eq b.size.length
  have short : y.S ≤ 1 := u.short.trans (Real.exp_le_one_iff.mpr
    (by nlinarith only [mul_pos q.beta hM]))
  have hzero : y.a.ω 0 = 1 := by rw [ha,zero_symbol]
  have ht : 0 < y.S/16 := by have := y.positive; positivity
  have hv' : v.heat = y.a := by
    have hh : v.heat.ω = y.a.ω := by rw [ha,←hv]; rfl
    generalize v.heat = a at hh ⊢
    generalize y.a = b at hh ⊢
    cases a with | mk x hx hx' =>
      cases b with | mk y hy hy' =>
        change x = y at hh
        subst y
        rfl
  have hE' : Arc.Entries (supply P) 2 ht (Real.exp t) y.field D := hE
  have hh (i j) : |p.G i j - v.G i j| ≤ d := by rw [hv,abs_sub_comm]; exact he _ _
  have hi := spread_mixed p v short hd hh
  have hj := hm b r H ht' hp hδ u short p v hd hh
  have hk := (constant_meas p.changed).sub (constant_meas v.changed)
  have hl := hu hw hT hA hi hj
  have hb := spread_average p v hv' (cube x hx) ha hd hd' he hv short ht P hw (hc hw) hE'
  have hn := hl.trans (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl)
  rw [variance_delta _ hi hk y.positive (mass_difference (hσ := zero_lt_one) (hu := le_rfl)
    p v hzero),Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg y.positive.le 6),
    hs] at hn
  rw [measure_zero p hx ha,measure_zero v hx ha]
  exact scalar_combine hw hn

end Comparison
end Critical.Shield.Reset
