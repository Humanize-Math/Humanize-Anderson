import Critical.SpatialRestartOrbitFrostFinal



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostStationsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.frost_stations (h : SensorSetup W φ m B K u₁)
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
      (_ : g.OrbitSite b r l y N σ J R C L)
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
