import Critical.TangentFlowSpacePairShift
noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory
open Critical.Shield.Method.Vary.Gauge.Shot.MotionData
set_option maxHeartbeats 480000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "Op" => UnitTorusOperator
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Warm

def rotatedSwitch {Z : Type} (F : Set Z) (X Y X' Y' : Tap → Slot Z) (l : Tap) :=
  rotatedGap F (Y l) (X l) (Y' l) (X' l)

def Joined (P : ProbabilityMeasure Ω) (U V a b : (ℕ → Ω) → Op) : Prop :=
  StationaryDerivative (Seed.product P : Measure (ℕ → Ω)) (fun z => (a z,b z))
      (fun z => (sandwich (a z) (U z),sandwich (b z) (V z)))

variable {F : Set (ℕ → Ω)} {X Y X' Y' : Tap → Slot (ℕ → Ω)} {c : ℂ}
  {U V a b : (ℕ → Ω) → Op} {s g H J : ℝ}

theorem simultaneous (h : Joined P U V a b)
    (hx : AtProbes P U a c X X') (hy : AtProbes P V b c Y Y') (hf : MeasurableSet F)
    (hp : SwitchCost ν₀ X' Y' (rotatedSwitch F X Y X' Y') g H s J) :
    SwitchCost ν₀ X Y (switch F X Y) g H s J ∧
      amount ν₀ (switch F X Y) s = amount ν₀ (rotatedSwitch F X Y X' Y') s := by
  let p := fun z => (a z,b z)
  let q := fun z => (sandwich (a z) (U z),sandwich (b z) (V z))
  have hs : StationaryDerivative ν₀ p q := h
  have x (l : Tap) : Rotation ν₀ q p c (X l) (X' l) :=
    Rotation.extend (hx l) (ContinuousLinearMap.fst ℝ Op Op) (fun _ => norm_fst_le _)
      (fun _ => rfl) (fun _ => rfl)
  have y (l : Tap) : Rotation ν₀ q p c (Y l) (Y' l) :=
    Rotation.extend (hy l) (ContinuousLinearMap.snd ℝ Op Op) (fun _ => norm_snd_le _)
      (fun _ => rfl) (fun _ => rfl)
  have z (l : Tap) : Rotation ν₀ q p c (switch F X Y l) (rotatedSwitch F X Y X' Y' l) :=
    (y l).common (x l) hf
  have e₁ (l m) := (z l).second (h:=hs) (y m)
  have e₂ (l m) := (z l).second (h:=hs) (x m)
  have t₁ (l m n) := (z l).third (h:=hs) (y m) (y n)
  have t₂ (l m n) := (z l).third (h:=hs) (x m) (y n)
  have t₃ (l m n) := (z l).third (h:=hs) (x m) (x n)
  have ez : spatialMean ν₀ (switch F X Y) = spatialMean ν₀ (rotatedSwitch F X Y X' Y') :=
    funext fun u => ((z (sample u)).correct (h:=hs)).2
  refine ⟨⟨?_,?_,?_,?_,?_⟩,by simp only [amount,ez]⟩
  · simpa only [e₁] using hp.pair₁
  · simpa only [e₂] using hp.pair₂
  · simpa only [t₁] using hp.term₁
  · simpa only [t₂] using hp.term₂
  · simpa only [t₃] using hp.term₃

end Warm
end Critical.Tangent.Cubic
