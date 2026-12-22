import PaperAlignment.CommonSafeNet
import Critical.SpatialRestartOrbitFrostStations
import Critical.SpatialRestartOrbitFrostWindows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeOFrostStationsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}


open Tangent Tangent.Origin Tangent.Radii Tangent.Match
open scoped ScoreNoise
local notation "Input" => ℝ × State × State

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}


open Tangent.Cylindrical Channel Tangent.Cylindrical.Local
open Tangent.Even Tangent.Even.Pieces
open Meter.Drop Trajectory.FirstContact.Outer.Residual
open Lifts (MatrixData)

variable {C₃ η₃ δ₃ κ₃ L₃ c₃ D₃ ρ : ℝ} {D' η : ℝ}
local notation "S₀" => radiusTime y
local notation "i₀" => g.grid.firstFace y
local notation "U₀" => g.gridPhase (i₀) (b r)
local notation "k₀" => kinetic (b r)
local notation "last" => g.grid.firstFace (-β*M)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "e₀" => arcDirection b r l (σ • L)


namespace Board

open Alarm.OffBall Room Even
variable {u₁ : ℝ}

theorem SensorSetup.safe_frost_stations (h : SensorSetup W φ m B K u₁)
    (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) (hD : 163850*frostRatio m ≤ D₃) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M₀ : ℝ, 0 < θ → θ ≤ 1/5000000000 → θ ≤ ξ/100000 →
    ∀ᶠ N in atTop, ∀ {M D₀ y r l σ C : ℝ} {g : Gauge W φ m B M}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (_ : g.SafeOrbitSite b r l y N σ J R C L)
      (d : Board g (-M,b r,0) N θ M₀) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ M →
      let v := arcDirection b r l (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius M M θ 0) (b r).2.1 v
      (∀ i ≤ p.grid.part.count, p.observedDepth i Y (g.flat_shot p.grid i) ≤ N^(ξ/1024)*σ/2) →
      ∀ p₀ : g.Shot y, ∃ k : ℕ, ∃ a : ℝ, |a| ≤ σ ∧
        p.FrostSafe k Y (0,v,0) a N σ ξ ρ D₃ p₀ ∧ p.FrostLong k Y (0,v,0) a σ D₃ p₀ := by
  obtain ⟨a₀⟩ := frost_lens_charges q
  obtain ⟨hL,_,_⟩ := frostRatio_ge m
  have hD₀ : 0 < D₃ := by linarith only [hL,hD]
  let ρ := min (a₀.κ/3000) (β/128/D₃)
  have hρ : 0 < ρ := lt_min (div_pos a₀.hκ (by norm_num))
    (div_pos (div_pos q.beta (by norm_num)) hD₀)
  have hρ' : ρ*D₃ ≤ β/128 := (le_div_iff₀ hD₀).mp (min_le_right _ _)
  refine ⟨ρ,hρ,?_⟩
  have h₀ := h.frost_collect hwidth hsc hB family hnorm hT hh hδ hβ hg hd hξ hu₀
  have h₁ := FlatBoard.frost_chosen W φ m hd hB family hT hh hδ hβ a₀ hξ hu₀
  filter_upwards [h₀,h₁,eventually_ge_atTop (0:ℝ)] with R hc hr hR
  filter_upwards [hc,hr,eventually_ge_atTop (0:ℝ)] with J hc hr hJ
  intro θ M₀ hθ hθ₁ hθ₂
  obtain ⟨N₀,hw⟩ := eventually_atTop.1 (frost_linear_rings W φ m B)
  filter_upwards [hc θ M₀ hθ hθ₁ hθ₂,hr hθ D₃,eventually_ge_atTop N₀,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (2*m.d.φ.radius),
    eventually_ge_atTop (64:ℝ), Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hc hr hn hφ hm hN hroot
  intro M D₀ y r l σ C g b L e d p hsig hline hM v Y hprice p₀
  have hv := e.positive
  by_cases he : v = 0
  · refine ⟨0,0,(abs_zero.trans_le hv.le),?_⟩
    rw [he]
    exact p.frost_idle 0 Y p₀ (by linarith only [hN]) hv.le
  let r₀ := Tangent.Radii.radius M M θ 0
  let a := Shot.factor M r₀ (b r).2.1 Y
  have hs : Trajectory.Body.Safe β (2*J) M (b r) := by
    refine { e.safe with bound := e.safe.bound.trans_le ?_ }
    gcongr
    linarith only [hJ]
  have hP : (-M,b r,(0:State)) ∈ Plate β J M := by
    change M ≤ - -M ∧ - -M ≤ (⌊M⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -M) (b r)
    rw [neg_neg]; exact ⟨le_rfl,(Nat.lt_floor_add_one _).le,hs⟩
  have hthrough : Through (g.sample (b r)) P (-β*M) (2*R) := by
    intro i hi t ht _
    refine (e.interior.bound i hi t ht).le.trans ?_
    have ht₀ := (g.sample (b r)).i.variance_pos
    gcongr
    linarith only [hR]
  have hp := Real.pi_pos.trans_le e.safe.strength.1
  have hg' := pos_of_mul_pos_left hp (Real.sqrt_nonneg _)
  have hq : (b r).2.1^2 * N ≤ 64 := by
    refine (mul_le_mul_of_nonneg_left e.lower (sq_nonneg _)).trans ?_
    have hπ := e.safe.strength.2.trans (show 2*Real.pi ≤ 8 by linarith only [Real.pi_le_four])
    have hc := pow_le_pow_left₀ hp.le hπ 2
    rw [mul_pow,Real.sq_sqrt g.pos.le] at hc
    exact hc.trans (by norm_num)
  have hw₀ : (b r).2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg (b r).2.1)]
  obtain ⟨_,_,_,ha⟩ := macro_velocity d.fit p.grid.fit e.mass hv e.unit e.slope hJ hroot hg' hw₀
  obtain ⟨hf,hz⟩ := hc d hsig hline hP hg' hq hv e.mass e.unit e.slope he hthrough p hM hprice
  have hy : y < -β*M := e.stop.trans_lt (by linarith only [mul_pos q.beta g.pos])
  obtain ⟨i,_,hh',hgood⟩ := hr p (fun _ hl => hsig.mask hl) hs hthrough e.lower e.upper hv
    hρ.le (min_le_left _ _) hρ' hf hz p₀ ⟨e.start,hy⟩
  refine ⟨i,a,ha he,hgood,?_⟩
  have he' : g.grid.logPoint g.grid.k = -β*M := final_radius (g.sample 0)
  have hi : g.grid.firstFace y < g.grid.k := by
    exact lt_of_not_ge fun hge => (not_le.mpr hy)
      (he'.ge.trans ((g.grid.logPoint_mono hge).trans p₀.arc.1))
  exact (hz i).frost_long hd p₀ hi hh' hv.le (hφ.trans e.lower) (hm.trans e.lower)
    ((hw M (hn.trans e.lower)).2 _ hi p₀.arc hy.le) hD

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeOFrostWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1780000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}


open Tangent Tangent.Origin Tangent.Radii Tangent.Match
open scoped ScoreNoise
local notation "Input" => ℝ × State × State

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}


open Tangent.Cylindrical Channel Tangent.Cylindrical.Local
open Tangent.Even Tangent.Even.Pieces
open Meter.Drop Trajectory.FirstContact.Outer.Residual
open Lifts (MatrixData)

variable {C₃ η₃ δ₃ κ₃ L₃ c₃ D₃ ρ : ℝ} {D' η : ℝ}
local notation "S₀" => radiusTime y
local notation "i₀" => g.grid.firstFace y
local notation "U₀" => g.gridPhase (i₀) (b r)
local notation "k₀" => kinetic (b r)
local notation "last" => g.grid.firstFace (-β*M)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "e₀" => arcDirection b r l (σ • L)


namespace Board

open Alarm.OffBall Room Even
variable {u₁ : ℝ}

theorem SensorSetup.safe_frost_windows (h : SensorSetup W φ m B K u₁)
    (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M₀ : ℝ, 0 < θ → θ ≤ 1/5000000000 → θ ≤ ξ/100000 →
    ∀ β₀ > (0:ℝ), ∃ α : ℝ, 0 < α ∧ α ≤ β₀ ∧ ∀ᶠ N in atTop,
    ∀ {M D₀ y r l σ C : ℝ} {g : Gauge W φ m B M}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (_ : g.SafeOrbitSite b r l y N σ J R C L)
      (d : Board g (-M,b r,0) N θ M₀) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ M →
      let v := arcDirection b r l (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius M M θ 0) (b r).2.1 v
      (∀ i ≤ p.grid.part.count, p.observedDepth i Y (g.flat_shot p.grid i) ≤ N^(ξ/1024)*σ/2) →
      ∀ {a : Coordinates.Kinetic} {Q : (ℕ → Ω) → UnitTorusOperator},
        r ∈ Ioo (0:ℝ) 1 →
        (∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024) → ‖a‖ ≤ β/2048 →
        HasDerivAt (fun t => kinetic (b t)) (σ • L) r →
        (∀ᵐ z ∂law₀, HasDerivAt (fun u =>
          Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (τ (-y)) a z) (Q z) r) →
        Meter.KernelReader W Q →
        ∀ C₁ : ℝ, 2 ≤ C₁ →
          Nonempty (Room.OrbitBundle g (g.grid.firstFace y) (b r) (τ (-y)) (kinetic (b r))
            (Meter.moved (g.gridPhase (g.grid.firstFace y) (b r)) (τ (-y)) a Q (kinetic (b r)))
            N ξ σ C₁ (α/N^(ξ/100000))) := by
  obtain ⟨K₁,δ₁,hK₁,hδ₁,htest⟩ := frost_pulse_tests q
  obtain ⟨D',η,hbase⟩ := Meter.replay_rates (half_pos q.beta) (by unfold heatCost; positivity :
    0 ≤ heatCost)
  obtain ⟨L₃,κ₃,_,hκ,hk⟩ := Meter.rapid_kernel (half_pos hbase.decay)
  let c₃ := min (κ₃/2) (δ₁/8)
  have hc : 0 < c₃ := lt_min (half_pos hκ) (by positivity)
  have hc₁ : 2*c₃ ≤ κ₃ := by linarith only [show c₃ ≤ κ₃/2 from min_le_left _ _]
  have hc₂ : 2*c₃ ≤ δ₁/4 := by linarith only [show c₃ ≤ δ₁/8 from min_le_right _ _]
  let D₃ := max (max 8 (163850*frostRatio m)) ((8*historyExponent m+500)/c₃)
  have hD₁ : 8 ≤ D₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hD₂ : 163850*frostRatio m ≤ D₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hD₃ : 8*historyExponent m+500 ≤ c₃*D₃ :=
    (div_le_iff₀' hc).mp (le_max_right _ _)
  obtain ⟨ρ,hρ,hq⟩ := h.safe_frost_stations hwidth hsc hB family hnorm hT hh hδ hβ
    hg hd hξ hu₀ hD₂
  filter_upwards [hq] with R hq
  filter_upwards [hq,eventually_gt_atTop (800:ℝ)] with J hq hJ
  intro θ M₀ hθ hθ₁ hθ₂ β₀ hβ₀
  let α := min (min β₀ (1/128)) (min (ρ/256) (min (1/D₃) (c₃/128)))
  have hD₀ : 0 < D₃ := by linarith only [hD₁]
  have hα : 0 < α := by unfold α; positivity
  have ha₁ : α ≤ 1/128 := (min_le_left _ _).trans (min_le_right _ _)
  have ha₂ : α ≤ ρ/256 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : α ≤ 1/D₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha₄ : α ≤ c₃/128 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨α,hα,(min_le_left _ _).trans (min_le_left _ _),?_⟩
  obtain ⟨C,Z,θ₁,d,hrep⟩ := replay_windows W φ m B J
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (hrep.and ((raw_windows W φ m B).and (annularGain_large 128)))
  filter_upwards [hq θ M₀ hθ hθ₁ hθ₂,
    FlatBoard.frost_schedule hξ (by linarith only [hu₀]) hρ hθ hθ₂,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop N₀,
    eventually_ge_atTop (3*K₁^2),eventually_ge_atTop L₃,eventually_ge_atTop D',
    eventually_ge_atTop (2*Real.pi/β)] with N hq hscale hN hn hk₁ hL hD' hπ
  intro M D₀ y r l σ C g b L e db p hs hl hD v Y hprice a Q hr hx ha hv hp q₀ C₁ hC₁
  obtain ⟨hrep,hw,hann⟩ := h₀ M (hn.trans e.lower)
  obtain ⟨rep⟩ := hrep g
  have hy : -M ≤ y := by linarith only [g.pos,e.start]
  have hy₀ : y ≤ -β*M := by linarith only [e.stop,mul_pos q.beta g.pos]
  have hy₁ : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hy₀,mul_pos q.beta g.pos])
  have hy₂ : 2*Real.pi*Real.exp y ≤ 1 := by
    rw [←div_inv_eq_mul,div_le_iff₀ (inv_pos.mpr (Real.exp_pos _)),one_mul,←Real.exp_neg]
    linarith only [Real.add_one_le_exp (-y),hy₀,(div_le_iff₀' q.beta).mp (hπ.trans e.lower)]
  have hs₀ : radiusTime y ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hy₁
  have he : Real.sqrt (radiusTime y) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have hm : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have he' : D' ≤ rep.X :=
    hD'.trans (e.lower.trans (hm.trans ((Real.exp_le_exp.mpr (by linarith only [g.pos] :
      M ≤ 2*M)).trans ((le_self_pow₀ (Real.one_le_exp_iff.mpr (by linarith only [g.pos]))
        (by decide : (6:ℕ) ≠ 0)).trans rep.grow))))
  have p₀ := g.strip_shot hy hy₀
  obtain ⟨k,c₀,hc₀,hf,hfar⟩ := hq e db p hs hl hD hprice p₀
  have hτ : τ (-y) = radiusTime y := by rw [RealAxis.HeatSymbol.time,neg_neg];rfl
  refine e.frost_bundle (hw g) p₀ db.room.self_of_nhds hr hx ha hv hp q₀ p k Y c₀ hc₀ hf
    hfar hann (hscale e.lower e.upper) hs₀ (htest _ p₀.bound p₀.arc ⟨hy₁,hy₂⟩)
    hδ₁ (hk₁.trans (e.lower.trans hm)) (hL.trans (e.lower.trans hm)) hD₁ hc hc₁ hc₂ hD₃ ?_
    (by have hpos := zero_lt_one.trans_le hN; positivity) ?_ ?_ ?_ ?_ hC₁
  · rw [hτ] at hp ⊢
    filter_upwards [rep.frost_derivative p₀ hy hs₀ (by rwa [he]) e.regular hr hN hJ hx ha
      e.positive e.unit hv e.slope e.mass hp hbase he' hk] with z hz
    intro ht p
    have hu := hz.2 ht p.1 p.2
    rw [rep.formula,he,neg_mul] at hu
    exact hu
  · rw [mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _).ne']
    linarith only [ha₁]
  · have hh := div_le_self hα.le (Real.one_le_rpow hN (by positivity : 0 ≤ ξ/100000))
    linarith only [hh,ha₂]
  · exact (le_div_iff₀ hD₀).mp ((div_le_self hα.le
      (Real.one_le_rpow hN (by positivity : 0 ≤ ξ/100000))).trans ha₃)
  have hh := div_le_self hα.le (Real.one_le_rpow hN (by positivity : 0 ≤ ξ/100000))
  linarith only [hh,ha₄]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
