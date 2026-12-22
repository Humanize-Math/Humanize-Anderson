import PaperAlignment.WaveCancelPrice
import PaperAlignment.SingleRecord

/-! The quantitative variance estimate at an arbitrary recorded mesh
section, on the full physical probability space. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelRecordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelRecordTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) {J : ℝ}

def CancelRecordFall : Prop :=
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
    let y := recordContact W φ m p r h ht hp hd u
    ∀ p : Reference y, ∀ hs : 0 < y.S/16,
      Falls (supply P) (cancelKernel p hs) (Real.exp (-u.s)) C c

theorem cancel_record (h : CancelRecordFall W φ m L B) (hK : 0 < K) (hJ : 0 < J) (D : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
    let y := recordContact W φ m p r h ht hp hd u
    ∀ v : Reference y, v.G = 1 → matrixCube p.G (K/N) →
    PointCut.Entry (supply P) y.field (-u.s) N D →
    variance (Alarm.Kernel.constant y.field) (supply P) ≤ J/N →
    |v.fixedVariance (Shield.law P) - variance (Alarm.Kernel.constant y.field) (supply P)| ≤
      M*N^(-(1/4:ℝ))/N^2 := by
  obtain ⟨A,γ,hA,hγ,hf⟩ := h
  obtain ⟨U,C,hU,hC,hv⟩ := cancel_variance (μ := supply P)
    (show (0:ℝ) ≤ 14/15 by norm_num) (by norm_num) hγ
  have hm := cancelFactor_nonneg (β:=β) (K:=K) (C:=C) (D:=D) hA hU
  refine ⟨J+2*cancelFactor β K C D A U,by positivity,?_⟩
  filter_upwards [hf,cancel_price,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop K,small_sections q.beta] with N hf' h₀ hn hnk hsec
  intro p r h ht hp hd u y v hg hcube hE hV
  have hw := Real.exp_pos (-u.s)
  have he : y.S = Real.exp (-u.s)^2 := rfl
  have hs : 0 < y.S/16 := div_pos y.positive (by norm_num)
  have hy : Real.sqrt y.S ≤ 1 ∧ 2*Real.pi*Real.sqrt y.S ≤ 1 := hsec _ u.short
  rw [he,Real.sqrt_sq hw.le] at hy
  have hn' := zero_lt_one.trans_le hn
  have hG := matrixCube_of_upper p.symm p.cube
  have hq : y.a = matrixHeat p.G hG := rfl
  have hgate (i j) : |p.G i j - v.G i j| ≤ K/N := by rw [hg]; exact hcube i j
  have hentry : Arc.Entries (supply P) 4 hs (Real.exp (-u.s)) y.field (D*Arc.Scale.price N 4) :=
    hE 4 (by decide)
  have hpair := hv hw hy.1 hy.2 (div_nonneg hK.le hn'.le)
    ((div_le_one hn').mpr hnk) hA v hG hs hq hgate he hentry (hf' p r h ht hp hd u v hs)
  have hb := hpair.trans (cancel_power q.beta hK.le hC hA hU hn' h₀)
  exact cancel_readings v hG hq hm hn hV hb

end Critical.Shield.Reset.Comparison
end
