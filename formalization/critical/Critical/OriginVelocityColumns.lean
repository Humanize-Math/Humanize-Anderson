import Critical.OriginVelocityLength

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovColumnsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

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
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}



open scoped ComplexConjugate
open Room
namespace Shot

variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

def modeCost (P : ProbabilityMeasure Ω) (F : Ω → ℝ) (M : ℝ) :=
  Integrable F (P : Measure Ω) ∧ SquareBound (P : Measure Ω)
    (fun z => F z - ∫ u, F u ∂(P : Measure Ω)) M

def velocityMode (v : Input) :=
  (h.safe (k₀)).indicator (fun z => (p.insertionAt h v 0 z).re)

theorem velocity_mode (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) {D : ℝ} (hd : D ≤ M)
    (hx : SquareBound (ν₀) (Trajectory.centeredRead (Seed.product P)
      ((h.safe (k₀)).indicator (fun z =>
        Outer.Residual.variation (c₀) (h.earlierJet (k₀) v z) z unitVector unitVector))) D) :
    modeCost (Seed.product P) (p.velocityMode h v) M := by
  let V := (h.safe (k₀)).indicator (fun z =>
    Outer.Residual.variation (c₀) (h.earlierJet (k₀) v z) z unitVector unitVector)
  obtain ⟨d⟩ := drive_exists hw v
  have he := d.physical_eq hw p.bound p.arc (h.safe_meas p.bound) (Set.Subset.refl _)
    unitVector unitVector
  have hm : AEStronglyMeasurable V ν₀ := (d.measured (h.readTape p.bound p.arc)
    (h.safe_meas p.bound) unitVector unitVector).aestronglyMeasurable.congr he
  have hc : MemLp (Trajectory.centeredRead (Seed.product P) V) 2 ν₀ :=
    (memLp_two_iff_integrable_sq_norm (hm.sub aestronglyMeasurable_const)).mpr hx.int
  have hv : Integrable V ν₀ := ((hc.integrable one_le_two).add
    (integrable_const (∫ z, V z ∂ν₀))).congr (.of_forall fun _ => sub_add_cancel _ _)
  have heq : p.velocityMode h v = fun z => (V z).re := by
    ext z
    unfold velocityMode V
    by_cases hz : z ∈ h.safe (k₀)
    · have h₀ : (waveAt (c₀) z 0 : H) = Outer.Residual.state (c₀) z unitVector := by
        rw [wave_formula,Outer.Residual.state,liftOp,Contact.bare,ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.neg_apply,map_neg,sub_eq_add_neg]
      rw [indicator_of_mem hz,indicator_of_mem hz,insertionAt,h₀,Outer.Residual.variation,
        ← inner_conj_symm,Complex.conj_re]
    rw [indicator_of_not_mem hz,indicator_of_not_mem hz,Complex.zero_re]
  rw [heq]
  refine ⟨hv.re,hx.pos.trans hd,?_,?_⟩
  all_goals
    rw [show (∫ u, (V u).re ∂ν₀) = (∫ u, V u ∂ν₀).re from integral_re hv]
    have hb (z) : ‖(V z).re - (∫ u, V u ∂ν₀).re‖^2 ≤
        ‖Trajectory.centeredRead (Seed.product P) V z‖^2 := by
      rw [← Complex.sub_re,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
    have hi : Integrable (fun z => ‖(V z).re - (∫ u, V u ∂ν₀).re‖^2) ν₀ := hx.int.mono'
      ((hv.re.sub (integrable_const ((∫ u, V u ∂ν₀).re))).aestronglyMeasurable.norm.pow 2)
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hb z)
  · exact hi
  · exact (integral_mono hi hx.int hb).trans (hx.bound.trans (pow_le_pow_left₀ hx.pos hd 2))

end Shot
open Shot

theorem velocity_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let Z := fun v => modeCost (Seed.product P) (r.velocityMode h v) (3*root N^(-200:ℤ))
    Z lengthMove ∧ Z (scalarMove σ) ∧ Z (noiseMove w) ∧
      ∀ u : MatrixData, ‖u‖ ≤ 1 → Z (kineticMove u) := by
  filter_upwards [velocity_three W φ m hprof B J hu,
    velocity_length W φ m hprof B J hu,short_exp (b:=1) zero_lt_one] with N hf hh hl
  intro A θ s w hw p hp h r σ j ha hs Z
  obtain ⟨h₁,h₂,h₃⟩ := hf hw p hp ha hs
  have h₄ := hh hw p hp ha hs
  have he : Real.exp (-A) ≤ root N^(-200:ℤ) := by simpa using (hl p.low).le
  have hd : root N^(-200:ℤ) ≤ 3*root N^(-200:ℤ) := by linarith only [he,Real.exp_pos (-A)]
  exact ⟨r.velocity_mode h hw _ (by linarith only [he] :
    root N^(-200:ℤ)+2*Real.exp (-A) ≤ 3*root N^(-200:ℤ)) h₄,
    r.velocity_mode h hw _ hd h₁,r.velocity_mode h hw _ hd h₂,
    fun u hu => r.velocity_mode h hw _ hd (h₃ u hu)⟩

end Gauge
end Critical.Shield.Method.Vary

