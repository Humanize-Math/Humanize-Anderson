import Critical.TransitBoardRawRates
import Critical.TransitBoardRawTests
import Critical.TransitBoardArc
import Critical.TransitBoardClosing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice


namespace FlatBoard

def rawScale (U V D A : ℝ) := (U+V)/256 + (U+V+D)/A

theorem rawScale_bounds {U V D A J Q t : ℝ} (ha : 256 ≤ A)
    (hJ : 1024 < J) (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : 0 ≤ D)
    (h₁ : 256*t ≤ U) (h₂ : 768*Q*t ≤ U) :
    let σ := rawScale U V D A
    0 ≤ σ ∧ t ≤ σ ∧ Q*t ≤ σ/3 ∧ U+V+D ≤ A*σ ∧
      (0 < σ → 4*(U+V) < J*σ) ∧ (σ = 0 → U+V+D = 0) := by
  intro σ
  have ha' : 0 < A := by linarith
  have hp : (U+V)/256 ≤ σ := le_add_of_nonneg_right (by positivity)
  have he : U+V+D ≤ A*σ :=
    (div_le_iff₀' ha').mp (le_add_of_nonneg_left (by positivity))
  refine ⟨by linarith only [hu,hv,hp],by linarith only [h₁,hv,hp],
    by linarith only [h₂,hv,hp],he,?_,?_⟩
  · intro hs
    linarith only [mul_lt_mul_of_pos_right hJ hs,hp]
  · intro hs
    rw [hs,mul_zero] at he
    linarith only [hu,hv,hd,he]

theorem rawScale_absorb {U V D A : ℝ} (ha : 256 ≤ A)
    (ht : A^(1/50:ℝ) ≤ A/4) (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : 0 ≤ D)
    (hread : let σ := rawScale U V D A
             0 < σ → V ≤ (U+V)/20 + 8*σ ∧ D ≤ A^(1/50:ℝ)*σ) :
    let σ := rawScale U V D A
    V ≤ U ∧ σ ≤ U ∧ U+V+D ≤ A*U := by
  intro σ
  have ha' : 0 < A := by linarith
  have hσ : 0 ≤ σ := by unfold σ rawScale; positivity
  have he : U+V+D ≤ A*σ :=
    (div_le_iff₀' ha').mp (le_add_of_nonneg_left (by positivity))
  suffices hh : V ≤ U ∧ σ ≤ U from
    ⟨hh.1,hh.2,he.trans (mul_le_mul_of_nonneg_left hh.2 ha'.le)⟩
  rcases hσ.eq_or_lt with hz|hp
  · rw [← hz,mul_zero] at he
    exact ⟨by linarith only [hd,he,hu],hz.ge.trans hu⟩
  obtain ⟨hV,hD⟩ := hread hp
  have ht' : D/A ≤ σ/4 := (div_le_iff₀ ha').mpr (by
    linarith only [hD,mul_le_mul_of_nonneg_right ht hσ])
  have hb : (U+V)/A ≤ (U+V)/256 :=
    div_le_div_of_nonneg_left (add_nonneg hu hv) (by norm_num) ha
  have hsplit : σ = (U+V)/256 + ((U+V)/A+D/A) := by rw [← add_div]; rfl
  constructor <;> linarith only [hV,ht',hb,hsplit,hu]

theorem raw_start {θ : ℝ} {hb : β/2 ≤ 1/100000000}
    (path : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (hf : g.FreeLevel (levelState j w y f t))
    (hstart : FirstStationary W φ m.half B (J/2) (A₀) K hb)
    (htime : 1 + Real.log (8*(2+1+B+1))/2 ≤ (β/2)*(A₀)/20)
    (d : Board g (w₀) (A₀) θ M) (hg : 0 < (w₀).2.1.2.1)
    (hgain : |2*(v₀).2.1| + ‖(v₀).2.2‖ ≤ L) :
    let X := fixedColumn (Tangent.Radii.radius (A₀) (A₀) θ 0) (w₀).2.1.2.1 (v₀)
    |X.2.1| ≤ (L+|X.2.1|)/20 + |d.physicalReadings.m 0 X| := by
  intro X
  have ht' := Ioo_subset_Icc_self ht
  have hs := hstart.on_level (path.level t ht') (path.safe t ht') hf htime d.fit
    (d.price d.cumulant d.fourth)
  have hline : |d.physicalReadings.m 0 X + X.2.1| ≤
      Tangent.expense X.2.1 (X.2.2.1/(w₀).2.1.2.1) ‖X.2.2.2‖/20 :=
    (hs X rfl).2.1
  have h₀ : X.2.2.1/(w₀).2.1.2.1 = -(2*(v₀).2.1) := by
    change -(v₀).2.1*(2*(w₀).2.1.2.1)/(w₀).2.1.2.1 = _
    rw [div_eq_iff hg.ne']
    ring
  have h₁ : ‖X.2.2.2‖ = ‖(v₀).2.2‖ := norm_neg _
  rw [Tangent.expense,h₀,abs_neg,h₁,abs_norm] at hline
  have hz := abs_sub (d.physicalReadings.m 0 X + X.2.1) (d.physicalReadings.m 0 X)
  rw [add_sub_cancel_left] at hz
  linarith only [hgain,hline,hz]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
