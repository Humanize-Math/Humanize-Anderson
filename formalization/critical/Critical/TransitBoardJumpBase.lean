import Critical.TransitFlatNear
import Critical.TransitBoardJumpGap

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jumpBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open LinearFlow
variable {ℓ : ℕ}

/-- A face with an explicit side, even in a degenerate final interval. -/
structure DeckFace (g : Gauge W φ m B A) (y : ℝ) (ℓ : ℕ) : Prop where
  bound : ℓ ≤ g.grid.k
  arc : y ∈ g.grid.arc ℓ

namespace DeckFace

variable (p : g.DeckFace y ℓ)

open Classical in
def observedMode (k : Grid 4) (w : Input) (z : ℕ → Ω) :=
  if h : g.Room w then obs k ((h.contact p.bound p.arc).field z) else 0

theorem mode_eq (k : Grid 4) (h : g.Room w) (z : ℕ → Ω) :
    p.observedMode k w z = obs k ((h.contact p.bound p.arc).field z) := by
  rw [observedMode,dif_pos h]

theorem mode_meas (k : Grid 4) (w : Input) : Measurable (p.observedMode k w) := by
  by_cases h : g.Room w
  · simp_rw [funext (p.mode_eq k h)]
    let e := torusOperatorMode 1 k
    exact Complex.continuous_re.measurable.comp
      ((innerSL ℂ e).measurable.comp ((h.contact p.bound p.arc).field_meas e))
  have he : p.observedMode k w = fun _ => 0 := by
    funext z
    rw [observedMode,dif_neg h]
  rw [he]
  exact measurable_const

theorem uniform_mode :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Grid 4, ∀ w : Input, ∀ z, |p.observedMode k w z| ≤ C := by
  let M := q.setup.potential/g.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound g.startTime_pos.le
  let T := RealAxis.HeatSymbol.time (-y)/β
  have ht : 0 ≤ T := div_nonneg (RealAxis.HeatSymbol.time_pos _).le q.beta.le
  refine ⟨M+M*T*M,by positivity,?_⟩
  intro k w z
  by_cases h : g.Room w
  · rw [p.mode_eq k h]
    let c := h.contact p.bound p.arc
    have hv : ‖c.b.V z‖ ≤ M := h.bounded p.bound _
    have hr : ‖c.G z‖ ≤ T := (c.solve z).choose_spec.2
    exact (Shot.obs_cost _ _).trans ((norm_add_le _ _).trans
      (add_le_add (by rw [norm_neg];exact hv)
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hv hr (norm_nonneg _) hm)) hv (norm_nonneg _) (by positivity)))))
  rw [observedMode,dif_neg h,abs_zero]
  positivity

theorem mode_finite (k : Grid 4) (w : Input) : Integrable (p.observedMode k w) ν₀ := by
  obtain ⟨C,_,h⟩ := p.uniform_mode
  exact (integrable_const C).mono' (p.mode_meas k w).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact h k w z)

theorem mode_majorant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, g.Room w → g.Room u →
      ∃ D : (ℕ → Ω) → ℝ, Integrable (fun z => D z ^ 2) ν₀ ∧
        (∫ z, D z ^ 2 ∂ν₀) ≤ C*dist w u ^ 2 ∧
        ∀ k z, |p.observedMode k w z - p.observedMode k u z| ≤ D z := by
  obtain ⟨K,hK,hs⟩ := g.start_square
  let M := q.setup.potential/g.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound g.startTime_pos.le
  let T := RealAxis.HeatSymbol.time (-y)/β
  have ht : 0 ≤ T := div_nonneg (RealAxis.HeatSymbol.time_pos _).le q.beta.le
  let L := T*(8*(1+M*T)+T)
  have hl : 0 ≤ L := by unfold L; positivity
  let V := M+1
  let U := V + 2*(2*V*(T+L))*V
  let j := ℓ
  obtain ⟨C,hC,hc⟩ := m.phase_change W g.grid g.rolling_good.2.1.1 j hm
  let H := U*C
  refine ⟨H^2*K,by positivity,?_⟩
  intro w u h f
  obtain ⟨D,hi,hd,hv⟩ := hs h f
  refine ⟨fun z => H*D z,?_,?_,?_⟩
  · simp only [mul_pow]
    exact hi.const_mul (H^2)
  · simp only [mul_pow]
    rw [integral_const_mul,mul_assoc (H^2) K]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  intro k z
  let d := h.contact p.bound p.arc
  let e := f.contact p.bound p.arc
  have h₀ := dist_nonneg.trans (hv z).1
  have h₁ (i k) := (h.matrix_dist f i k).trans (hv z).1
  have hp := mul_nonneg (zero_le_one.trans hC) h₀
  have hv₁ : ‖d.b.V z‖ ≤ M := h.bounded p.bound _
  have hv₂ : ‖e.b.V z‖ ≤ M := f.bounded p.bound _
  have h₂ : ‖d.b.V z - e.b.V z‖ ≤ C*D z :=
    hc (restore W z) h.cube f.cube h.source f.source rfl rfl
      (h.stages p.bound _) (f.stages p.bound _) h₀ h₁ (hv z).2
  have hg : Lens.Pair (C*D z) (T+L) (d.G z) (e.G z) :=
    Lens.Pair.fit (d.solve z).choose_spec.2 (e.solve z).choose_spec.2
      (VaryMatrix.inverse_lip (d:=d.b) (e:=e.b) (z:=z)
        h.cube f.cube (h.kinetic_stage j) (f.kinetic_stage j)
        hp (fun i k => (h₁ i k).trans (le_mul_of_one_le_left h₀ hC))
        h₂ hv₂ (d.inverse z) (e.inverse z)
        (d.solve z).choose_spec.2 (e.solve z).choose_spec.2) hp hl
  have hV : Lens.Pair (C*D z) V (d.b.V z) (e.b.V z) :=
    Lens.Pair.fit hv₁ hv₂ (h₂.trans_eq (one_mul _).symm) hp zero_le_one
  have he : Lens.Pair (C*D z) U (d.field z) (e.field z) :=
    hV.neg.add ((hV.mul hg).mul hV)
  change _ ≤ U*C*D z
  rw [p.mode_eq k h,p.mode_eq k f,← map_sub,mul_assoc U C]
  exact (Shot.obs_cost k _).trans he.cost

theorem mode_second :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, g.Room w → g.Room u →
      ∀ k, Integrable (fun z => (p.observedMode k w z - p.observedMode k u z)^2) ν₀ ∧
        (∫ z, (p.observedMode k w z - p.observedMode k u z)^2 ∂ν₀) ≤ C * dist w u ^ 2 := by
  obtain ⟨C,hC,h⟩ := p.mode_majorant
  refine ⟨C,hC,?_⟩
  intro w u hw hu k
  obtain ⟨D,hi,hd,hv⟩ := h hw hu
  have hb (z : ℕ → Ω) : (p.observedMode k w z - p.observedMode k u z)^2 ≤ D z^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv k z) _
  have hx : Integrable (fun z => (p.observedMode k w z - p.observedMode k u z)^2) ν₀ := by
    refine hi.mono' ?_ (.of_forall fun z => ?_)
    · exact (((p.mode_meas k w).sub (p.mode_meas k u)).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  exact ⟨hx,(integral_mono hx hi hb).trans hd⟩

variable (p : g.DeckFace y ℓ) (h : g.Room w)

def modeState (k : Grid 4) (z : ℕ → Ω) : UnitTorusDomain :=
  ⟨(h.contact p.bound p.arc).G z (torusOperatorMode 1 k),
    ((h.contact p.bound p.arc).inverse z).inDomain _⟩

def speedMode (v : Input) (D : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :=
  let f := p.modeState h k z
  (-(Meter.refSum (radiusTime y) (kinetic w.2.1) k)^2) *
    (⟪kineticJet v.2.1 f + D z (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ).re

def actualMode (v : Input) (k : Grid 4) :=
  p.speedMode h v (h.jet v g.surface (ℓ)) k

open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

include h in
theorem room_small : ‖(kinetic w.2.1)‖ < 1/8 := h.principal.trans_lt (by linarith only [q.short])

theorem mode_symbol : (c₀).a.ω = matrixSymbol (G w.2.1) := by
  have he : h.data.G = G w.2.1 := (values _ _ h.inside).2.2
  rw [← he]
  rfl

theorem mode_frame :
    Secure (c₀).b t₀ (kinetic w.2.1) (t₀/β) ∧ Meter.Frame (c₀).b (kinetic w.2.1) ∧
      Frozen.field (c₀).b y w.2.1 = (c₀).field := by
  have hd := frozen_data (c₀) (room_small h).le (p.mode_symbol h)
  have he : arcPotential (c₀).a (c₀).b (-(c₀).s) = (c₀).field := funext (c₀).arc_field
  rw [he] at hd
  change Secure (c₀).b (radiusTime (- -y)) (kinetic w.2.1) (radiusTime (- -y)/β) ∧
    Meter.Frame (c₀).b (kinetic w.2.1) ∧ Frozen.field (c₀).b (- -y) w.2.1 = _ at hd
  rw [neg_neg] at hd
  exact hd

theorem mode_screen : screen t₀ (kinetic w.2.1) = (c₀).a.L (c₀).s := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [screen,harmonics_repr (shift_sum (Mass.pos y) (room_small h).le),
    RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,p.mode_symbol h,
    show RealAxis.HeatSymbol.time (c₀).s = t₀ by
      change Real.exp (- -y)^2 = _
      rw [neg_neg]
      rfl]
  rfl

theorem mode_solve (k : Grid 4) (z : ℕ → Ω) :
    addBounded ((c₀).b.A z) (screen t₀ (kinetic w.2.1)) (p.modeState h k z) = e k := by
  rw [p.mode_screen h]
  exact ((c₀).inverse z).apply_inverse _

theorem mode_read (k : Grid 4) (z : ℕ → Ω) :
    p.observedMode k w z = ordinary (c₀).b t₀ (kinetic w.2.1) k z := by
  obtain ⟨hs,hf,he⟩ := p.mode_frame h
  rw [p.mode_eq k h,Frozen.read hs hf,he]

def fixedMode (v : Input) (k : Grid 4) (u : ℝ) (z : ℕ → Ω) :=
  ordinary (c₀).b t₀ ((kinetic w.2.1) + u • kinetic v.2.1) k z

theorem fixed_bounded (v : Input) (k : Grid 4) :
    Frozen.BoundedChange (p.fixedMode h v k) :=
  Frozen.bounded_ordinary (p.mode_frame h).1 (room_small h) k

end DeckFace
end Gauge
end Critical.Shield.Method.Vary
