import Critical.SlotHeatRuns
import Critical.MeterSensorOuter
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance sensorRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 910000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {κ : ℝ}

/-- Grid tests without prescribing the auxiliary restart depth. -/
def RowSensorRunsWith (B κ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/5000000000 ∧ ∀ᶠ M in atTop, ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
          OuterSensorTests W φ m B J R N C θ M hu K₁ K₂ K₃) ∧
      finish J R (observe W φ m B J R a)


open Alarm.Selection
variable {φ W d s m} {finish : ℝ → ℝ → Rules → Prop}

theorem RowSensorRunsWith.slot {hu : d.s.β ≤ 1/100000000} {H K u : ℝ}
    (h : RowSensorRunsWith φ W d s m B κ hu finish)
    (hc : Calibrated φ W d s m B H) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hw : Gauge.Board.SensorSetup W φ m B K u) (hs : Gauge.Board.RestartCover W φ m B K) :
    SlotRunsWith φ W d s m B κ hu finish := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hcov := Gauge.covered g hh hB hw.base hc.gap.le hu hT hg hc.screens
  have ht := hw.offers hs hB g hc.basis.normalized hT hh hc.gap.le hu hg
  have hact := Gauge.Board.pulse_activity W φ m hB g hT hh hc.gap.le hu hg
  have hroom := Gauge.Board.sound_room W φ m hB g le_rfl hw.earlier hT hh hc.gap.le hu hg
  have hjets : Gauge.Board.DecisionJets W φ m B := Gauge.Board.sensor_jets W φ m B
  have hwidth : Gauge.Board.SensorLayout W φ m B :=
    ⟨K,(le_max_right _ _).trans hw.width,hw.localized⟩
  have hplate := Gauge.Board.plate_prices W φ m hB g le_rfl hw.deep hT hh hc.gap.le hu hg hjets hwidth
  have hcal := Gauge.Board.calibrated_all W φ m hB g hw.base hw.full hw.half hT hh hc.gap.le hu hg
  have hsup : Gauge.Board.PulseSupply W φ m B K := Gauge.Board.mid_power W φ m hB g K
    hw.spatial_plus hT hh hc.gap.le hu hg hjets ((le_max_right _ _).trans hw.width) hw.localized
  have hquiet := hsup.quiet hB g.profiles hw.localized hh
  refine (h.and_eventually (ht.and (hcov.and (hact.and (hroom.and (hplate.and (hcal.and hquiet))))))).mono ?_
  rintro R ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
  refine ⟨h₁,(h₂.and_eventually (h₃.and (h₄.and (h₅.and (h₆.and (h₇.and (h₈.and h₉))))))).mono ?_⟩
  rintro J ⟨hJ,⟨n,hn,χ,hχ,hp⟩,hv,hA,⟨n₀,_,hS⟩,hP,hᵣ,hq₀⟩ Kₓ δ₀ hδ₀
  obtain ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',
      ⟨θ,ht,hθ,hchoose⟩,hs⟩ := hJ Kₓ δ₀ hδ₀
  let b₀ := ⌈2/θ⌉₊
  let f := 60+Gauge.Board.historyWidth (2*n*b₀)+Gauge.Board.slotOfferWidth θ n b₀+
    Gauge.Board.slotDepth θ n b₀
  let width := f+2+2*(4*n)
  let r := Gauge.Board.pdepth θ width + Gauge.Board.restartPower θ n b₀ width + 1
  let D := width+r+7
  have hchoose₂ := hp r D f (by unfold f; omega) θ ht (by linarith only [hθ])
    (by unfold D width; omega) (by unfold r width; omega) (by unfold D; omega)
    (by unfold f b₀; omega) (by unfold f b₀; omega) (by unfold f b₀; omega)
    (by unfold r width b₀; omega)
  obtain ⟨M,hM,hb,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (hchoose.and hchoose₂)).exists
  obtain ⟨c₁,F,hc₁,hec,hF,hzone,hqb⟩ := hq₀ ht (by linarith only [hθ]) M
  refine ⟨C,K,δ,c,hk,hd,hc',hC,hK,hk',hd',hd₀,hr,hr',
    ⟨θ,ht,hθ,M,hM,c₁,hc₁,F,hF,?_⟩,hs⟩
  intro q₀ _
  obtain ⟨q₁,hq⟩ := exists_nat_gt (2/θ)
  have hθr : 2 ≤ θ*q₁ := by rw [mul_comm];exact ((div_lt_iff₀ ht).mp hq).le
  refine ⟨q₁,hθr,?_⟩
  intro K₁ K₂ K₃
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (hA.and ((hS q₁).and hP))
  filter_upwards [hb K₁ K₂ K₃,hqb,he q₀ q₁,hv,he n₀ q₁,eventually_ge_atTop A₀,hᵣ,
    Gauge.Board.eighth_prices W φ m B J C θ M hB hc.basis.normalized hh hu g.profiles n₀ q₁,
    Gauge.Board.radiusIndependent_size W φ m B hc.basis.normalized (by linarith only [hh]),
    Gauge.Board.inner_prices W φ m B hc.basis.normalized (by linarith only [hh]) hjets hu
      (by linarith only [Gauge.crudePrice_history m]),
    Gauge.Shot.calibration_safe W φ m J R hu hw.half]
    with N hN hqo hE hV hF₀ hL hcert heighth hsize hinner hsafe
  refine hN.slot hqo (hE hV) (hF₀ hV) heighth hsize hinner ht hθ hθr hc₁ hec hF hzone ?_
  intro A w v z n ha hl he hp hy hq
  obtain ⟨h₁,h₂,h₃⟩ := h₀ A (hL.trans z.fit.low)
  exact ⟨fun _ hi => hsafe hV ha hl he z.room z.fit.high
      (z.radius_upper hi) (v.scheduled z.fit hu hi) z.room.self_of_nhds,
    fun _ hi => hcert hV z ha hl he hp hy hq hi,
    h₁ z hp hy, h₂ z hp hy, h₃ z hp hy⟩

end Critical.Trajectory.Chart
