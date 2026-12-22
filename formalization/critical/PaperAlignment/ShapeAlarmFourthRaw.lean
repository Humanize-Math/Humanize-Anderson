import PaperAlignment.ShapeAlarmFourthFlat
import PaperAlignment.InitialWind
import Critical.TangentFourthThree
import Critical.TangentFourthMass


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmFourthRaw : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance instShapeAlarmFourthRawTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ η ξ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)


theorem ShapeFlight.noise_fourth (r : p.ShapeFlight h η ξ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t) (hf : p.Signal h σ t φ) :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2+t^(-127:ℤ)/σ^2)
      (fun z k => p.noiseResidual h k z) := by
  unfold Signal at hf
  exact (hf.sub (r.insert_noise hw f)).transfer (.of_forall fun z => p.noise_difference h z)

theorem ShapeFlight.noise_symbol (r : p.ShapeFlight h η ξ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t) (hf : p.Signal h σ t φ)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (hg : 0 < w.2.1.2.1)
    (hs : Estimate (shifted φ h.data.i.ε (c₀).S h.data.G) (b*σ^2)) :
    Estimate (p.pairedSymbol h hw σ (0,0,w.2.1.2.1,0))
      (σ^2*((2*(w.2.1.2.1))⁻¹*(40960*t^(-127:ℤ)+2*(w.2.1.2.1)^2*b))) := by
  have hx := r.noise_fourth hw f hf
  let v : Bloc := (0,0,2*(w.2.1.2.1)^2,0)
  let F := shifted φ h.data.i.ε (c₀).S h.data.G
  have hj (k) := noise_integral (p := p) (h := h) hw r.cutoff hm hg σ k
  have he := Fourth.lifted (f := p.spectrum h hw σ v - (2*(w.2.1.2.1)^2) • F)
    hx (fun k => (hj k).1) (fun k => (hj k).2)
  rw [map_sub,map_smul,show even F = F from Fourth.even_shifted _ _ _ _] at he
  have hh := he.add (hs.scale (2*(w.2.1.2.1)^2))
  have hl : (2*(w.2.1.2.1)) • ((0,0,w.2.1.2.1,0) : Bloc) = v := by
    simp [v,Prod.smul_mk]
    ring
  change Estimate (p.pairedSymbol h hw σ v - (2*(w.2.1.2.1)^2) • F + (2*(w.2.1.2.1)^2) • F) _ at hh
  rw [sub_add_cancel,← hl,map_smul] at hh
  have hd := hh.scale (2*(w.2.1.2.1))⁻¹
  rw [inv_smul_smul₀ (by positivity : 2*(w.2.1.2.1) ≠ 0),
    abs_of_pos (by positivity : 0 < (2*(w.2.1.2.1))⁻¹),
    abs_of_pos (by positivity : 0 < 2*(w.2.1.2.1)^2)] at hd
  refine hd.weaken (le_of_eq ?_)
  have hp := f.room
  generalize t^(-127:ℤ)=l
  ring_nf
  field_simp
  ring

theorem ShapeFlight.mass_symbol (r : p.ShapeFlight h η ξ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hr : p.liftRows h σ t) :
    Estimate (p.pairedSymbol h hw σ (0,1,0,0))
      (σ^2*(20480*(2*(16*t^(-45:ℤ))+16*t^(-45:ℤ)*t^(-45:ℤ)+t^(-127:ℤ)))) := by
  let U := fun z k => (h.safe (k₀)).indicator (p.responseAt h (scalarMove σ) k) z
  have hs := f.room
  have he := (((square_fourth hr hs).scale (-(1/σ^2))).shut (E₀)).sub (r.insert_mass hw f)
  have hu := he.transfer (V := U) (by
    refine .of_forall fun z => ?_
    funext k
    by_cases hz : z ∈ E₀ <;>
      simp [inserted_apply,hz,U,p.scalar_response h])
  have hi (k : I) : Integrable (fun z => U z k) ν₀ :=
    (integrable_indicator_iff (h.safe_meas p.bound)).mpr (p.response_int h hw (scalarMove σ) k)
  have hh (k : I) : (∫ z, U z k ∂ν₀) = p.spectrum h hw σ (0,1,0,0) k := by
    unfold U
    rw [integral_indicator (h.safe_meas p.bound),p.spectrum_expansion,scalar_forward]
  refine (Fourth.lifted hu hi hh).weaken (le_of_eq ?_)
  rw [abs_neg,abs_of_pos (by positivity : 0 < 1/σ^2)]
  generalize t^(-127:ℤ)=l
  generalize t^(-45:ℤ)=l'
  ring_nf
  field_simp
  ring


open TwoLoop.Return.Difference.Fourth.Wind (windPrice)

theorem ShapeFlight.matrix_symbol (r : p.ShapeFlight h η ξ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hr : p.liftRows h σ t) (hj : s.grid.firstFace y < s.grid.k) (u : MatrixData) :
    Estimate (p.pairedSymbol h hw σ (0,0,0,u))
      (20480*((quadExpense σ t (prefactor s (c₀).S) ‖u‖+t^(-127:ℤ)/σ^2*‖u‖)*σ^4)
        +131073*(256*t^(-45:ℤ)*σ^2*‖u‖)) := by
  have hs := f.room
  let v := kineticMove u
  let U := fun z k => (h.safe (k₀)).indicator (p.matrixDiff h u k) z
  unfold liftRows at hr
  have hg := quad_brackets (c₀) v.2.1 h.cube rfl hs r.time
    (field_four (p:=p) (h:=h) hj hs r.time hr) hr
  have hh := (((hg.scale (-1)).shut (E₀)).sub (r.insert_matrix hw f u)).transfer
    (V := U) (by
      refine .of_forall fun z => ?_
      funext k
      by_cases hz : z ∈ E₀ <;>
        simp [U,inserted_apply,hz,matrixDiff_eq,v])
  have hi (k : I) : Integrable (fun z => U z k) ν₀ :=
    (integrable_indicator_iff (h.safe_meas p.bound)).mpr (matrixDiff_int hr hs hw u k).1
  have hu (k : I) : (∫ z, U z k ∂ν₀) = (p.spectrum h hw σ (0,0,0,u)-p.edgeRead h u) k := by
    unfold U
    rw [integral_indicator (h.safe_meas p.bound)]
    exact (matrixDiff_int hr hs hw u k).2
  have hf := Fourth.lifted hh hi hu
  rw [map_sub] at hf
  have he := hf.add (edge_estimate (p:=p) (h:=h) hs hr u)
  rw [sub_add_cancel,abs_neg,abs_one,one_mul] at he
  rw [r.time] at he ⊢
  exact he

theorem shape_mass_cheap (ht : 40960 ≤ t) :
    20480*(2*(16*t^(-45:ℤ))+16*t^(-45:ℤ)*t^(-45:ℤ)+t^(-127:ℤ)) ≤ t^(-30:ℤ) := by
  have hp : 2 ≤ t := by linarith only [ht]
  have hx := zero_lt_two.trans_le hp
  have hh (n : ℤ) : Scale t n (t^n) := ⟨hp,by positivity,le_rfl⟩
  have hf := (hh (-45)).times 16 (by norm_num) (by linarith only [ht])
  have he := ((hf.times 2 (by norm_num) hp).add (hf.mul (hh (-45)))
    (l := -42) (by decide) (by decide)).add (hh (-127)) (l := -41) (by decide) (by decide)
  exact ((he.times 20480 (by norm_num) (by linarith only [ht])).widen (by decide)).le

theorem ShapeFlight.matrix_decay (r : p.ShapeFlight h η ξ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hr : p.liftRows h σ t) (hj : s.grid.firstFace y < s.grid.k)
    (hh : Scale t 3 (prefactor s (c₀).S)) (ht : 131073 ≤ t) (hk : windPrice ≤ t)
    (u : MatrixData) :
    Estimate (p.pairedSymbol h hw σ (0,0,0,u)) (σ^2*(t^(-20:ℤ)*‖u‖)) := by
  have hs := f.room
  refine (r.matrix_symbol hw f hr hj u).weaken ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (wind_decay hh ht hk) (norm_nonneg u)) (sq_nonneg _))
  unfold quadExpense
  generalize t^(-45:ℤ) = l
  generalize t^(-127:ℤ) = b
  ring_nf
  field_simp
  ring
end Shot
end Gauge
end Critical.Shield.Method.Vary

end
