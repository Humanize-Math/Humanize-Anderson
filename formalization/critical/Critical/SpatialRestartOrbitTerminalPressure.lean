import Critical.SpatialRestartOrbitTerminalTransfer
import Critical.TransitArcGreenLate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalPressureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open Alarm.OffBall Alarm.OffBall.Source Even.Pieces
open Critical.Collar.Profile (layouts)
variable {χ ρ D₁ : ℝ} {n o : ℕ}

local notation "rad" => (fun k => Real.exp (b.grid.atTime k))

section
omit [StandardBorelSpace Ω] [Nonempty Ω]

theorem front_radius (i : ℕ) : (b.front i).S = (rad i)^2 := by
  rw [b.front_time,two_mul,Real.exp_add,sq]

theorem front_exp (i : ℕ) : Real.exp (-(b.front i).s) = rad i := by
  change Real.exp (- -b.grid.atTime i) = _
  rw [neg_neg]

theorem front_end (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) :
    b.grid.atTime i < -β*A ∧ (level) i < s.grid.k := by
  have ha : θ*Real.log A ≤ b.grid.atTime (i+1)-b.grid.atTime i := by
    rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show i+1 ≤ endIndex from hi),min_eq_left hi.le]
    exact (b.grid.part.widths i hi).1
  have hm := (b.grid.ordered (show i+1 ≤ endIndex from hi)).trans_eq b.grid.last
  have hu : b.grid.atTime i < -β*A := by linarith only [ha,hl,hm]
  refine ⟨hu, lt_of_le_of_ne (s.flat_shot b.grid i).bound ?_⟩
  intro he
  have hv : s.grid.logPoint ((level) i) ≤ b.grid.atTime i := (s.flat_shot b.grid i).arc.1
  have hh : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  rw [he,hh] at hv
  exact (not_le.mpr hu) hv

private theorem turn_lens_price {b T t u : ℝ} (ha : 1 ≤ A) (hχ : 2 ≤ χ*A) (hu : 0 < u)
    (ht : b^2 ≤ 2*T) (hw : T ≤ A^24*u) (hr : t ≤ b/A^13) :
    t ≤ χ*Real.sqrt u := by
  have hp := zero_lt_one.trans_le ha
  have he : b ≤ 2*A^12*Real.sqrt u := by
    have hh : b^2 ≤ (2*A^12*Real.sqrt u)^2 := by
      rw [mul_pow,mul_pow,←pow_mul,Real.sq_sqrt hu.le]
      have h₂ : 0 ≤ A^24*u := by positivity
      have hh : (12:ℕ)*2 = 24 := rfl
      rw [hh]
      linarith only [h₂,ht,hw]
    exact le_of_sq_le_sq hh (by positivity)
  refine hr.trans ((div_le_iff₀ (by positivity)).mpr (he.trans ?_))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ
    (by positivity : 0 ≤ A^12)) (Real.sqrt_nonneg _)).trans_eq ?_
  ring


theorem turn_lens (i : ℕ) (hχ : 2 ≤ χ*A) (hr : max s.buffer ρ ≤ rad i/A^13) :
    ∀ l < (level) i, s.grid.t ((level) i) ≤ A^24*s.grid.t (l+1) →
      max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1)) := by
  intro l _ hl
  have ht := b.front_after i
  rw [b.front_radius] at ht
  exact turn_lens_price (by linarith only [s.large]) hχ (s.grid.pos _) ht hl hr

def TurnStable (i : ℕ) (κ ρ c : ℝ) : Prop :=
  ∀ y x : UnitTorus, ∃ F : Set ((ℕ → Ω) × (ℕ → Ω)),
    (insideRefresh W y ρ).real F ≤ Real.exp (-(256*(c+2))*A)/8 ∧
    ∀ᵐ z ∂insideRefresh W y ρ, z ∉ F →
      h.Quiet ((level) i) 24 y z.1 → h.Quiet ((level) i) 24 y z.2 →
      Green.pressure (b.front i) z.1 x (rad (i+1)) κ ≤
        Green.pressure (b.front i) z.2 x (rad (i+1)) κ + A^(-1/3:ℝ)/2

def TurnTested (i : ℕ) (D c : ℝ) : Prop :=
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧
    (ν₀).real E + (ν₀).real E ≤ Real.exp (-(256*(c+2))*A)/8 ∧
    ∀ z ∉ E, Room.ColumnTest (b.front i) z s.startTime (rad i) D

def turnHalf (i : ℕ) (κ : ℝ) (x : UnitTorus) : Set (ℕ → Ω) :=
  {z | A^(-1/3:ℝ)/2 < Green.pressure (b.front i) z x (rad (i+1)) κ}

theorem turnHalf_meas (i : ℕ) (κ : ℝ) (x : UnitTorus) :
    MeasurableSet (b.turnHalf i κ x) :=
  measurableSet_lt measurable_const (Green.pressure_meas _ _ _ _)

end

omit [Nonempty Ω] in
theorem turn_stable_test (i : ℕ)
    (ht : ∀ x, (ν₀).real (b.turnHalf i κ x) ≤ Real.exp (-greenRate o A*A)/8)
    (ha : ∀ (y : UnitTorus) (V : Set (ℕ → Ω)),
      MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] V →
      (ν₀).real ({z | ¬ h.Quiet ((level) i) 24 y z} ∩ V) ≤
        Real.exp (-greenRate o A*A)/16 * (ν₀).real V + Real.exp (-(256*(c+2))*A)/16)
    (hd : b.TurnStable i κ ρ c) :
    b.TurnPressure i κ ρ c o := by
  intro y S hS x
  obtain ⟨F,hF,h⟩ := hd y x
  let U := Metric.closedBall y ρ
  have hi : Indep (rawInfo W U).space (rawInfo W Uᶜ).space (ν₀) :=
    rawRead_indep W disjoint_compl_right
  refine Twin.refreshed_small (rawInfo W Uᶜ).le (rawInfo W U).le hi hS
    (b.turnHalf_meas i κ x) (b.turnHigh_meas i κ x) (F:=F)
    (Real.exp_pos _).le (ht x) hF (ha y) ?_
  filter_upwards [h] with z hz hf h₁ h₂ he
  have hu := hz hf (not_not.mp h₁) (not_not.mp h₂)
  change A^(-1/3:ℝ) < Green.pressure (b.front i) z.1 x (rad (i+1)) κ at he
  change A^(-1/3:ℝ)/2 < Green.pressure (b.front i) z.2 x (rad (i+1)) κ
  linarith only [hu,he]

omit [Nonempty Ω] in
theorem turn_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hD : 0 ≤ D₁) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ},
      A ≤ -w.1 → i < b.grid.part.count → 1 ≤ θ*Real.log A → θ ≤ 1/50000 →
      ∀ {ρ c : ℝ}, ρ + s.buffer ≤ Real.exp (b.grid.atTime i)/A^12 →
        s.startTime ≤ (Real.exp (b.grid.atTime i)/A^10)^2 →
        b.TurnTested i D₁ c → b.TurnStable i g.κ ρ c := by
  obtain ⟨J₀,hJ,hf⟩ := Green.distant_pair q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  have hK := add_nonneg (localFee_nn D₁) hJ
  filter_upwards [g.shift_price hK,eventually_ge_atTop (16:ℝ),eventually_ge_atTop layouts.choose,
    eventually_ge_atTop (8*m.dependency),eventually_ge_atTop (8*m.d.φ.radius),
    eventually_ge_atTop (8/β)] with A hn ha hL hd hφ hβ
  intro s w h θ D₀ b i hw hi hl hu ρ c hr hτ hcol
  have hπ : 2*Real.pi < A := by linarith only [ha,Real.pi_le_four]
  have hA := (div_le_iff₀' q.beta).mp hβ
  have h₁ := (b.front_slender hi.le hA).1
  have h₂ := (b.front_slender hi hA).1
  rw [b.front_exp] at h₁ h₂
  let r := s.flat_shot b.grid i
  have hpos := Real.exp_pos (b.grid.atTime i)
  have ht := b.front_radius i
  have ht' := b.front_radius (i+1)
  have hprep : ∀ z, Decay.Prepared ((b.front i).b.V z) (Real.exp (-(b.front i).s)) heatCost :=
    h.prior_prepared r.bound r.arc (Real.exp_pos _) rfl
  have hslow : (b.front i).S ≤ Real.exp (b.grid.atTime (i+1))^2 :=
    ht.le.trans (pow_le_pow_left₀ hpos.le (Real.exp_le_exp.mpr (b.grid.ordered (Nat.le_succ i))) _)
  have hfee := hn (b.front_ratio hi hl hu).2
  rw [ht,ht'] at hfee
  intro x y
  obtain ⟨E,hE,hp,he⟩ := hcol
  refine ⟨Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E,?_,?_⟩
  · exact (Twin.both_exceptions (μ:=ν₀) (rawInfo W (Metric.closedBall x ρ)ᶜ).le hE).trans hp
  have hh := h.compact_kernel (b.front_end hi hl).2 r.arc hw ha hL hπ hd hφ hpos h₁ ht hr hτ hD x
  have hd' := hf (b.front i) h.cube rfl (b.front_slender hi.le hA) hprep
  filter_upwards [hh] with z hz h₀' h₁' h₂'
  refine le_trans (g.perturb (b.front i) hpos ht y (Real.exp_pos _) h₂ hslow z.1 z.2
    (by have := s.pos; positivity : 0 ≤ (localFee D₁+J₀)*A^(-1/2:ℝ)) ?_)
    (add_le_add le_rfl ?_)
  · intro p
    have hf' := hd' z.1 z.2 p
    dsimp only at hf'
    rw [b.front_exp] at hf'
    exact Green.combine_fees b.grid.fit.positive.le le_rfl hpos
      (Arc.weight_pos hpos _ _) (localFee_nn _) hJ
      (hz h₁' h₂' (he _ (fun h => h₀' (Or.inl h))) (he _ (fun h => h₀' (Or.inr h))) p) hf'
  · rwa [ht]

theorem turn_stability (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (g : Green.Scheme β heatCost) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
        {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ},
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        i < b.grid.part.count → 1 ≤ θ*Real.log A → θ ≤ 1/50000 →
        ∀ {ρ c : ℝ}, 256*(c+2)+1 ≤ 8*ζ₀.val →
        ρ + s.buffer ≤ Real.exp (b.grid.atTime i)/A^12 →
        s.startTime ≤ (Real.exp (b.grid.atTime i)/A^10)^2 →
        b.TurnStable i g.κ ρ c := by
  filter_upwards [physical_columns W φ m hb hf hc hT hh hδ hu] with R hR
  filter_upwards [hR] with J hJ
  obtain ⟨D,hD,hcol⟩ := hJ
  filter_upwards [turn_columns W φ m B g hD,hcol] with A hp ha
  intro s x h θ D₀ b i hx hv hi hl ht ρ c hζ hr hτ
  have hw : A ≤ -(-A,x,(0:State)).1 := by simp
  apply hp b hw hi hl ht hr hτ
  have h₁ := (b.front_end hi hl).1
  let r := s.flat_shot b.grid i
  have hv' : Through (s.rolling (-(-A,x,(0:State)).1) x) P (b.grid.atTime i) R := by
    change Through (s.rolling (- -A) x) P _ _
    rw [neg_neg]
    apply (s.through s x le_rfl rfl h₁).mpr
    exact fun j hj t h ht => hv j hj t h (ht.trans h₁.le)
  obtain ⟨E,hE,he,hc⟩ := ha h (show Gauge W φ m B (- -A) by rw [neg_neg]; exact s) r.bound r.arc hw
    (by simp) (by change _ < -β*(- -A); rwa [neg_neg]) (by change Trajectory.Body.Safe β J (- -A) x; rwa [neg_neg]) hv'
  have he' : (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*A)) := by simpa only [neg_neg] using he
  exact ⟨E,hE,(add_le_add he' he').trans
    (Twin.doubled_tail (by linarith only [s.large]) (Spatial.Deep.depth_pos ζ₀).le hζ le_rfl),hc⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
