import Critical.SpatialRestartOrbitTerminalPressure

/-! Uniform heat moments on actual plates, including the closed integer endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalTailInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
set_option maxRecDepth 2000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}




open Scan

private theorem turn_cold_data (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J : ℝ, ∃ e : TailRange, e.z ≤ 1 ∧
      PeelControl W φ q m 2 B J (rateAt l) e ∧
        ∀ K : ℝ, 1 < (β/6)^(1/4:ℝ)*K → PrefixMode W φ q m 2 B J K (rateAt l) := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 d.profiles d.moving hB
  filter_upwards [eventually_ge_atTop D] with l hD
  intro J
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt l)
    d.profiles d.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e d.profiles d.moving
    (by norm_num) hB hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from
    (MeanPath.first W φ m 2 J _ d.profiles d.moving hB hu)
    hp (h J _ e (hD.trans (le_max_right _ _)) hu)
  obtain ⟨_,h'⟩ := ht.prefix
  exact ⟨e,hu,ht,fun _ hK => h'.mixedMode hB d hK (ht.mixed hB d)
    (fun _ => ht.retained_anchors hB d)⟩

private theorem turn_early (g : Gauge W φ m B M) {x : State} (hl : A ≤ M)
    (hy : -A ≤ y) :
    (g.sample x).r.logPoint 0 ≤ y-Real.log 2/2 := by
  have hb : Real.log (Real.sqrt (g.grid.t 0)) ≤ Real.log (Real.exp (-M)/2) :=
    Real.log_le_log (Real.sqrt_pos.mpr (g.grid.pos 0)) g.initial_radius
  have h₀ : (g.sample x).r.logPoint 0 ≤ Real.log (Real.exp (-M)/2) := by
    rw [Mesh.logPoint,Nat.zero_min]
    exact hb
  refine h₀.trans ?_
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
  exact sub_le_sub ((neg_le_neg hl).trans hy)
    (half_le_self (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))


def TurnCold (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {j : ℕ} {y : ℝ},
    Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
    ∀ (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j), -A ≤ y → y < -β*A →
    ∀ l : ℕ, 0 < l → ∀ p : UnitTorus × UnitTorus,
      Bound ν₀ l (fun z => physicalHeatSmoothedKernel (Board.Green.cold (h.contact hj.le hy))
        ((h.contact hj.le hy).field z) p)
        (Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price A l/(Real.exp y)^6))


private theorem tube {a : Contact (ℕ → Ω) β} {l : ℕ} {S : ℝ} {p : UnitTorus × UnitTorus} {R : ℝ}
    (hu : 0 < S/32) (he : a.S = S)
    (hB : Bound ν₀ l (fun z => physicalHeatSmoothedKernel hu (a.field z) p) R) :
    Bound ν₀ l (fun z => physicalHeatSmoothedKernel (Board.Green.cold a) (a.field z) p) R := by
  subst S
  exact hB


private theorem turn_before (a : Course (Space Ω) m) (ha : a.i.length = A)
    (hx : AdmissibleRecord W φ q m 2 B J a) (hv : Through a P (-β*A) R)
    (hj : j < a.r.k) (hy : y ∈ a.r.arc j) (hhi : y < -β*A)
    (hr : 5*R < rates.height φ β J)
    (ht : ∀ a : Course (Space Ω) m, a.i.length = A →
      AdmissibleRecord W φ q m 2 B J a → ∀ j ≤ a.r.k,
      withinCap a P (rates.height φ β J*a.i.variance) j → priorSafe a P j) :
    PointCut.BeforeRecord W φ m B J rates a j := by
  have hcap : withinCap a P (rates.height φ β J*a.i.variance) j := by
    intro i hi t hti
    have he : t ≤ y := hti.2.trans ((a.r.logPoint_mono hi).trans hy.1)
    exact (hv i (hi.trans hj).le t hti (he.trans hhi.le)).trans_lt
      (mul_lt_mul_of_pos_right hr a.i.variance_pos)
  exact ⟨hx,ht a ha hx j hj.le hcap,hcap⟩

private theorem turn_face (w : Input) (h : s.Room w)
    {j : ℕ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hx : Trajectory.Body.Safe β J A w.2.1) (hv : Through (s.sample w.2.1) P (-β*A) R)
    (hr : 5*R < rates.height φ β J)
    (ht : ∀ a : Course (Space Ω) m, a.i.length = A →
      AdmissibleRecord W φ q m 2 B J a → ∀ j ≤ a.r.k,
      withinCap a P (rates.height φ β J*a.i.variance) j → priorSafe a P j)
    (hl : -A ≤ y) (hu : y < -β*A) (l : ℕ) (hl' : 0 < l) (p : UnitTorus × UnitTorus)
    (hn : (-w.1) = A) (hc : ∀ (g : Gauge W φ m B (-w.1)), (-w.1) = A → A ≤ (-w.1) → ⌊(-w.1)⌋₊ = ⌊A⌋₊ →
    ∀ {j : ℕ} (hj : j < s.grid.k), PointCut.BeforeRecord W φ m B J rates (g.sample w.2.1) j →
      ∀ {y : ℝ} (hy : y ∈ s.grid.arc j), y < -β*(-w.1) →
      (g.sample w.2.1).r.logPoint 0 ≤ y-Real.log 2/2 →
      ∀ p : ℕ, 0 < p → ∀ x z, Bound ν₀ p (fun u =>
        physicalHeatSmoothedKernel (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity) ((h.contact hj.le hy).field u) (x,z))
        (Arc.weight (Real.exp y) x z*(C*Arc.Scale.price A p/(Real.exp y)^6))) :
    Bound ν₀ l (fun z => physicalHeatSmoothedKernel (Board.Green.cold (h.contact hj.le hy))
      ((h.contact hj.le hy).field z) p)
      (Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price A l/(Real.exp y)^6)) := by
  subst A
  obtain ⟨hj',hy',_⟩ := h.pulse_arc s le_rfl rfl hj hy hu
  have he := turn_before (s.sample w.2.1) (s.at_length _) (s.valid hx) hv hj' hy' hu hr ht
  refine tube (a:=h.contact hj.le hy) (S:=radiusTime y) (p:=p) (l:=l)
    (by have := Alarm.Mass.pos y; positivity)
    (h.true_arc_time hj.le hy) ?_
  exact hc s rfl le_rfl rfl hj he hy hu (turn_early s (x:=w.2.1) le_rfl hl) l hl' p.1 p.2

theorem turn_cold (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ J in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ A in atTop, TurnCold W φ m B J R C A := by
  obtain ⟨K,hK,hm,hk⟩ := fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ.trans (le_mul_of_one_le_left q.beta.le (by norm_num))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,h⟩ := (turn_cold_data W φ m hB d hT).exists
  filter_upwards [large_height φ (rateAt l) q.beta (6*R)] with J hJ
  obtain ⟨e,hz,hp,hmean⟩ := h J
  obtain ⟨C,hC,hc⟩ := prefix_cold hp hz d.moving d.profiles
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,trusted (by norm_num) hB d hh hK hk' hT hp (hmean K hm)] with A hc ht
  intro s x hu j y hx hv hj hy hlo hhi l' hl' p
  exact turn_face (-A,x,0) hu hj hy hx hv (rates:=rateAt l)
    (by linarith only [hR,hJ]) ht hlo hhi l' hl' p (neg_neg A) (hc hu)
end Room

open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical
open Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
variable {θ ρ c D₀ χ : ℝ} {i : ℕ}

namespace FlatBoard
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h : s.Room (-A,x,0)} (b : FlatBoard h θ D₀)
open Shot.Thermal Room Even Board Alarm.OffBall Alarm.OffBall.Source
local notation "rad" => (fun k => Real.exp (b.grid.atTime k))
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_floor (i : ℕ) (hN : 100*Real.log 2 ≤ Real.log A) :
    -A ≤ b.grid.atTime i := by
  refine le_trans ?_ (b.grid.ordered (Nat.zero_le i))
  rw [b.grid.first]
  have hh : -A + Real.log 2 ≤ Tangent.Radii.phase A A θ 0 := by
    linarith only [b.grid.fit.time_zero,hN]
  rw [Tangent.Radii.firstTime,Real.le_log_iff_exp_le (b.grid.fit.pos (Nat.zero_le _))]
  have ht := Real.exp_le_exp.mpr hh
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] at ht
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ht |>.trans
    (b.grid.fit.brackets (Nat.zero_le _)).1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) :
    ∀ᶠ A in atTop, Room.TurnCold W φ m B J R C A →
      ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
        {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ},
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        i < b.grid.part.count → 1 ≤ θ*Real.log A → θ ≤ 1/50000 → ∀ u : UnitTorus,
          (ν₀).real (b.turnHalf i g.κ u) ≤ Real.exp (-(2*A^(1/8:ℝ))) := by
  filter_upwards [g.pressure_half_tail (μ:=(Seed.product P : Measure (ℕ → Ω))) hC,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2)),
    eventually_ge_atTop (8/β)] with A ht hn hβ
  intro hc s x h θ D₀ b i hx hv hi hl hu u
  obtain ⟨hl',hu'⟩ := b.front_ratio hi hl hu
  have hh := (b.front_slender hi ((div_le_iff₀' q.beta).mp hβ)).1
  obtain ⟨h₁,h₂⟩ := b.front_end hi hl
  have h₃ : (b.front i).S ≤ (b.front (i+1)).S :=
    (le_mul_of_one_le_left (b.front i).positive.le (by norm_num : (1:ℝ) ≤ 4)).trans hl'
  have he := ht le_rfl (Real.exp_pos (b.grid.atTime i)) (a:=b.front (i+1))
    (b:=b.front i) (b.front_radius i) hh h₃ hu'
    (hc h hx hv h₂ (s.flat_shot b.grid i).arc (b.turn_floor i hn) h₁ _
      (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos s.pos))) u
  rw [b.front_exp] at he
  exact he

theorem turn_late (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (g : Green.Scheme β heatCost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ > (0:ℝ), ∀ D : ℕ, ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
        {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ},
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        i < b.grid.part.count → 1 ≤ θ*Real.log A → θ ≤ 1/50000 →
        ∀ {ρ u c : ℝ}, 256*(c+2)+1 ≤ u → 256*(c+2)+1 ≤ 8*ζ₀.val →
        h.RawCells (s.grid.firstFace (b.grid.atTime i)) χ u →
        ρ ≤ Real.exp (b.grid.atTime i)/A^13 →
        A^28*s.startTime ≤ (Real.exp (b.grid.atTime i))^2 →
        b.TurnPressure i g.κ ρ c D := by
  filter_upwards [turn_stability W φ m hb hf hc hT hh hδ hu g, eventually_gt_atTop (0:ℝ)]
    with R hR hr
  filter_upwards [hR,Room.turn_cold W φ m hb hf hT hh hδ hu hr] with J hJ h₀
  obtain ⟨C,hC,hc'⟩ := h₀
  intro χ hχ D
  filter_upwards [hJ,hc',turn_tail (J:=J) (R:=R) W φ m B g hC.le,green_half_price D,
    green_refresh_price q hχ D 24, eventually_ge_atTop (bufferPrice m φ B),
    eventually_ge_atTop (2/χ)] with A hs he ht hp hq hbuf hn
  intro s x h θ D₀ b i hx hv hi hl ht' ρ u c hu' hζ hcell hρ hτ
  have hk := (b.front_end hi hl).2
  obtain ⟨hb₀,hτ'⟩ := late_buffer s ((Nat.zero_le _).trans_lt hk) hbuf
    (Real.exp_pos (b.grid.atTime i)) hτ
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp hn
  have htest := hs b hx hv hi hl ht' hζ (buffer_pair (by linarith only [s.large])
    (Real.exp_pos (b.grid.atTime i)) hρ hb₀) hτ'
  refine b.turn_stable_test i (fun u => (ht he b hx hv hi hl ht' u).trans (hp b.grid.fit)) ?_ htest
  intro y V hV
  exact (h.conditional_quiet hk.le hcell 24 y y hV (b.turn_lens i hχ' (max_le hb₀ hρ))).trans
    (hq ((Nat.cast_le.mpr hk.le).trans s.grid.count) hu' measureReal_nonneg)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
