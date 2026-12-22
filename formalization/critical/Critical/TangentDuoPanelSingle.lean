import Critical.TangentDuoPanelRecorded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPanelSingleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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



variable {h : s.Room w} {D₀ : ℝ}


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem plate_step_reserve {σ : ℝ} (hn : 1 ≤ N) (hs : 0 ≤ σ)
    (h₁ : N ≤ A) (h₂ : A ≤ 2*N) :
    reserve A (N^(1/50:ℝ)*σ) ≤ A^(-1/5:ℝ)*duoScale N σ/2 := by
  have hp := zero_lt_one.trans_le hn
  have ha := hn.trans h₁
  have hu := hp.trans_le h₁
  have hc : A^(1/10:ℝ) ≤ 2*N^(1/10:ℝ) := by
    refine (Real.rpow_le_rpow hu.le h₂ (by norm_num : (0:ℝ) ≤ 1/10)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/10:ℝ) ≤ 1)
  have he : N^(1/50:ℝ) ≤ A^(1/50:ℝ) := Real.rpow_le_rpow hp.le h₁ (by norm_num)
  have hz : A^(1/5000:ℝ)*A^(-1/8:ℝ)*(N^(1/50:ℝ)) ≤ A^(-1/5:ℝ)*(2*N^(1/10:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A^(1/5000:ℝ)*A^(-1/8:ℝ))).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hc (Real.rpow_pos_of_pos hu _).le))
    rw [←Real.rpow_add hu,←Real.rpow_add hu,←Real.rpow_add hu]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  unfold reserve duoScale Tangent.Origin.root
  rw [←Real.rpow_mul_natCast hp.le,show (1/100:ℝ)*(10:ℕ) = 1/10 by norm_num]
  linarith only [mul_le_mul_of_nonneg_right hz hs,
    show 0 ≤ A^(-1/5:ℝ)*N^(1/10:ℝ)*σ by positivity]

theorem SensorSetup.suffix_grid {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0,
    ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ t f : ℕ, 1 ≤ f →
    ∀ᶠ N in atTop, ∀ {A M C D₀ σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C A θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      let H := N^(1/50:ℝ)*σ
      let E := toMeasurable ν₀ (d.room.self_of_nhds.cloud (s.grid.firstFace (-β*A)) n
        (f+2+2*(4*n)))
      ∀ i < p.grid.part.count,
        (e ≠ 0 → p.ChartSlices i X (0,e,0) a H (t+Even.offsetDegree χ A) f n u
          E) →
        ∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
          (s.grid.firstFace (p.grid.atTime (i+1))))) 128 (p.insertionRow i X y) (reserve A H) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hu : 0 ≤ u := by linarith only [g.large,historyExponent_nonneg m]
  filter_upwards [terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    panel_survey W φ m hB family (frozenExponent_nonneg m K) hu g.motion g.restart hT hh
      hδ hβ hg] with R hc hs hp
  filter_upwards [hc,ht.eventually hs,hp,eventually_ge_atTop (0:ℝ)] with J hc hs hp hJ
  obtain ⟨n,hn,χ,hχ,hp⟩ := hp
  refine ⟨n,hn,χ,hχ,?_⟩
  intro θ hθ hθ' t f hf
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hc.and (hs.and ((hp (f+2+2*(4*n))).and
    ((chart_history_price g hd family hnorm hh hB hβ hθ hθ' hχ t f n hn hf).and
      (panel_high W φ m B g.localized)))))
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N h₀ hN h₂
  intro A M C D₀ σ x s d p hD hsig hline hP hr hg hq hrun b r v L hσ hm hL hl e X a H E i hi hhistory
  have hdc := SensorLine.common d hline hsig
  obtain ⟨hc,hs,hp,ht,hwide⟩ := hS A (h₀.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨_,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH : σ ≤ H := le_mul_of_one_le_left hσ.le
    (Real.one_le_rpow (by linarith only [hN]) (by norm_num))
  have hH₀ : 0 ≤ H := hσ.le.trans hH
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  have hshort : shortSize s (forward (Tangent.Radii.radius A A θ 0) x.2.1 X) ≤ A^9*H := by
    rw [hfwd]
    have hx := (d.compensate_arc hσ hm hL hl hJ h₂).2.2
    have h₁ := s.scheduled d.fit d.small (Nat.zero_le (Tangent.Radii.count N A θ))
    have ht : s.startTime ≤ (Tangent.Radii.radius N A θ 0)^2 := by
      have hu := (s.grid.onArc h₁.bound h₁.arc).before
      change s.grid.t _ ≤ RealAxis.HeatSymbol.time (-Real.log (Tangent.Radii.radius N A θ 0)) at hu
      rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos (Nat.zero_le _))] at hu
      exact s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) h₁.bound).trans hu)
    simp only [Readings.size,compensation,Tangent.expense,abs_zero,zero_mul,zero_add,abs_norm,
      abs_mul,abs_of_nonneg (sq_nonneg (Tangent.Radii.radius N A θ 0)),abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    have h₃ : duoScale N σ ≤ A^9*H := by
      have hn : 1 ≤ N := by linarith only [hN]
      unfold duoScale Tangent.Origin.root
      rw [←Real.rpow_mul_natCast (zero_le_one.trans hn)]
      refine mul_le_mul ?_ hH hσ.le (pow_nonneg s.pos.le _)
      refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hn) d.fit.low 9)
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn
        (by norm_num : (1/100:ℝ)*(10:ℕ) ≤ ((9:ℕ):ℝ))
    refine le_trans ?_ h₃
    change ‖(0:ℝ)‖ + s.startTime*‖e.1‖ + ‖e.2.1‖ + ‖e.2.2‖ ≤ duoScale N σ
    rw [norm_zero,zero_add,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [hx,mul_le_mul_of_nonneg_right ht (abs_nonneg e.1),abs_nonneg e.2.1]
  refine ht p hD hdc hs₀ (hs _ hs' hrun)
    (fun j hj => hc _ p.room hP hq' hrun _ (p.terminal_before hj)) hr hH₀
    (hp p hs' hrun hdc.mask) (X:=X)
    (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)) hshort i hi ?_
  rw [hfwd]
  intro hv₀
  have hne : e ≠ 0 := by
    intro he
    exact hv₀ (by rw [he];rfl)
  have hF : |a| ≤ H := (ha hne).trans hH
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  rw [hfwd] at hv
  exact ⟨hF,p.chart_slices hd hdc
    (hwide p hH₀ hs₀ (X:=X) (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)) hF)
    (hhistory hne)⟩

theorem SensorSetup.suffix_slots {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0,
    ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ f : ℕ, 60 ≤ f →
    ∀ᶠ N in atTop, ∀ {A M C D₀ σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C A θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      ∀ i < p.grid.part.count,
        (∀ k ≤ i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        (e ≠ 0 → ∀ l ∈ p.faces i, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
          p.LargeSlots i l X H χ u) →
        ∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
          (s.grid.firstFace (p.grid.atTime (i+1))))) 128 (p.insertionRow i X y) (A^(-1/5:ℝ)*duoScale N σ/2) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hu : 24 ≤ u := by linarith only [g.large,historyExponent_nonneg m]
  have hw : Gauge.sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have he := panel_history_of_slots W φ m hB family K g.spatial hT hh hδ hβ hd hw g.localized
  let c := frozenExponent q m.H K
  have hc₀' : 0 ≤ c := frozenExponent_nonneg m K
  have hu' : c+13 ≤ u := (by linarith : c+13 ≤ c+234).trans g.large'
  obtain ⟨U,hU⟩ := recorded_read q
  filter_upwards [g.suffix_grid hsc hB family hnorm hT hh hδ hβ hg hd,
    terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    ht.eventually (terminal_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hcover.1 hcover.2),
    ht.eventually he] with R hR hcal hs hrp he
  filter_upwards [hR,hcal,ht.eventually hs,ht.eventually hrp,ht.eventually he,eventually_ge_atTop (0:ℝ)]
    with J hJ' hcal hs hrp he hJ
  obtain ⟨n,hn,χ,hχ,hp⟩ := hJ'
  refine ⟨n,hn,χ,hχ,?_⟩
  intro θ hθ hθ₂ f hf
  have hθ₁ : θ ≤ 1 := hθ₂.trans (by norm_num)
  let t : ℕ := 2
  let o := f+2+2*(4*n)
  let d₁ := order o ((o+2)*(6*n+7))
  have hχ' := offset_pos hχ
  have hh₁ : ∀ᶠ A in atTop, A^(1+13:ℕ) ≤ Real.exp (offsetGain χ/2*A) := by
    filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(1+13:ℕ))
      (offsetGain χ/2) (by positivity)).eventually
        (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A ha
    rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      one_mul] at ha
    exact ha
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (hcal.and (hs.and ((he hχ hθ hθ₁ o d₁ t).and
    ((account W φ m B).and ((terminal_size W φ m B hnorm (by linarith only [hh])).and
    ((panel_high W φ m B g.localized).and (hh₁.and (Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))))))
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hrp.and (panel_ahead W φ m B hd hβ hθ hθ₁ c d₁))
  filter_upwards [hp θ hθ hθ₂ t f (by omega),eventually_ge_atTop U,eventually_ge_atTop S,
    eventually_ge_atTop (2*Real.pi/β),eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hp hU₀ hS₀ hthin hA hN h₂
  intro A M C D₀ σ x s d p hD hsig hline hP hr hg hq hrun b r v L hσ hm hL hl e X H i hi hD₁ hentry
  let E := toMeasurable ν₀ (d.room.self_of_nhds.cloud (s.grid.firstFace (-β*A)) n o)
  let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
  intro y
  refine (hp d p hD hsig hline hP hr hg hq hrun (L:=L) (v:=v) hσ hm hL hl i hi ?_ y).mono
    (plate_step_reserve (by linarith only [hN]) hσ.le d.fit.low d.fit.high)
  intro hne
  obtain ⟨hrp,hahead⟩ := hS A (hS₀.trans d.fit.low)
  obtain ⟨hc,hs,he,hacc,hsize,hwide,hfee,hreport⟩ := h₀ A (hA.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨_,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH : σ ≤ H := le_mul_of_one_le_left hσ.le
    (Real.one_le_rpow (by linarith only [hN]) (by norm_num))
  have hH₀ : 0 ≤ H := hσ.le.trans hH
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hX := hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  have hF : |a| ≤ H := (ha hne).trans hH
  have hY := hsize p hH₀ hs₀ (X:=X) hX hF
  rw [hfwd] at hX
  have hY' := hsize p hH₀ hs₀ (X:=X) hX hF
  have hZ := hwide p hH₀ hs₀ (X:=X) hX hF
  have hsafe := hs d.room.self_of_nhds hs' hrun
  have hA₁ : N^(1/50:ℝ)*σ ≤ A^1*H := by
    have hu : 1 ≤ N := by linarith only [hN]
    have h₁ := Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (1/50:ℝ) ≤ 1)
    rw [Real.rpow_one] at h₁
    rw [pow_one]
    exact mul_le_mul (h₁.trans d.fit.low) hH hσ.le s.pos.le
  have hobs : ∀ k ≤ i, ∀ y, Bound ((ν₀).restrict
      (d.room.self_of_nhds.safe (s.grid.firstFace (p.grid.atTime k))))
      128 (p.terminalReading k X y) (Real.exp (offsetGain χ/2*A)*H) := by
    intro k hk y
    have hlt : s.grid.firstFace (p.grid.atTime k) ≤ s.grid.firstFace (-β*A) := by
      have hh := p.terminal_levels (hk.trans hi.le)
      change s.grid.firstFace (p.grid.atTime k) ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hh
      rwa [p.grid.last] at hh
    exact (p.terminal_reading_bound (hY k) ((hD₁ k hk).trans hA₁) hH₀ hD
      (hacc s) hreport (hsafe _ hlt) y).mono (mul_le_mul_of_nonneg_right hfee hH₀)
  have hden := fun k (hk : k < i+1) =>
    hc d.room.self_of_nhds p.room hP hq' hrun (s.flat_shot p.grid k) (p.terminal_before (hk.trans_le hi))

  have hslender {y : ℝ} (hy : y ≤ -β*A) : Alarm.Thermal.Slender y := by
    have hc₀ := q.beta
    have hε := (div_le_iff₀ hc₀).mp (hthin.trans d.fit.low)
    have hε' := Real.add_one_le_exp (-y)
    refine ⟨Real.exp_le_one_iff.mpr (hy.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) s.pos.le)), ?_⟩
    rw [← le_div_iff₀ (Real.exp_pos y),one_div,← Real.exp_neg]
    linarith only [hy,hε,hε']
  have hlt : s.grid.firstFace (p.grid.atTime (i+1)) ≤ s.grid.firstFace (-β*A) := by
    have hh := p.terminal_levels (show i+1 ≤ p.grid.part.count from hi)
    change _ ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hh
    rwa [p.grid.last] at hh
  have hs₁ := hrp d.room.self_of_nhds hs' hrun _ hlt
  have hs₂ : -(restartPrice m K + 2)*A ≤ -256*((c+64)*A) := by
    change -(1024*(c+64)+2)*A ≤ _
    linarith only [mul_nonneg hc₀' s.pos.le,s.pos]
  intro l hl hafter j hj hrec hj' hmin hmax
  have hslots := hentry hne l hl hafter
  let k := p.panelIndex i j
  have hk := (p.panel_index_base i j).1
  refine ⟨k,(p.panel_index_base i j).2,?_,
    he p hs' hrun hi hden (v:=(0,e,0)) (E:=E) rfl ((le_abs_self a).trans hF) hu
      (measurableSet_toMeasurable _ _) hZ hobs hl hslots hj hmax⟩
  refine hahead p hP.1 hl hj hj' hf hmin (hσ.trans_le hH) hu' (hs₁.trans (Real.exp_le_exp.mpr hs₂))
    (hY' _) (hZ _) ?_
  have hR₁ : p.observedDepth k X (s.flat_shot p.grid k) ≤ A*H := by
    rw [pow_one] at hA₁
    exact (hD₁ k hk).trans hA₁
  have hR₂ := (p.observedDepth_iff k X (s.flat_shot p.grid k) hfwd
    (mul_nonneg s.pos.le hH₀)).mp hR₁
  have hread := hU p (j:=k) (d₀:=t+offsetDegree χ A) (hU₀.trans d.fit.low) hH₀
    (by unfold t; omega) (fun {_} => hslender) hj' (p.recorded_level hl hj hrec) hR₂
  intro z
  exact (hread z).mono_measure (Measure.restrict_mono (Shot.later_safe _ (by
    rw [s.first_full hj']
    exact (hj.trans (Finset.mem_Ico.mp hl).2).le)) le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
