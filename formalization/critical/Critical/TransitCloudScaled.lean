import Critical.TransitCloudPrice
import Critical.TransitCloudResponse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudScaledInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

private theorem payment_replacement {A B Z t F U r : ℝ} (ht : 0 < t)
    (h : (A+Z*(t*F)^2)/t ≤ t*(B+Z*F^2)) :
    (A+(t*F)*(Z*(t*r)+U*(t*F+t*r)))/t ≤ t*(B+F*(Z*r+U*(F+r))) := by
  rw [div_le_iff₀ ht] at h ⊢
  linarith only [h]

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

theorem paired_price {D : ℕ} {C : ℝ} (hC : 0 ≤ C) (ε U : ℝ) (hi' : i ≤ j)
    (ht : t₀ ≤ A^D*t₁) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let L := regularSize q A D C
    let E := regularError q A D C ε
    let H := Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1))
      (by norm_num : (0:ℝ) < 16)) T)
    let R := Real.sqrt (ε/(10*q.setup.δ))
    h.pairedBudget hj hi z v V C ε U ≤ t₀*(H*L^2 + ‖T‖*(E*(2*L+E)) +
      (C/β)*(‖V j-V i‖*R + U*(C/β+R))) := by
  intro T L E H R
  have ha := h.earlier_price hj hi z v (V j) (V i) hC ε hi' ht
  dsimp only [earlierBudget,pairedBudget,columnSize] at ha ⊢
  rw [show (c₀).S/β*C = t₀*(C/β) by rw [h.face_time hj]; ring] at ha ⊢
  exact payment_replacement (U := U) (r := R) (s.grid.pos _) ha

theorem Response.bound {x : UnitTorus} {C ε : ℝ} {n : ℕ} {D : ℕ} (hi' : i < j)
    (hk : h.Response hj hi' z x C ε n)
    (hC : 0 ≤ C) (ht : t₀ ≤ A^D*t₁) :
    ∃ I : Finset ℕ, I.card ≤ n ∧ I ⊆ Finset.Ico i j ∧
    h.NearLayers z x (A^2*Real.sqrt t₀) i j I ∧
    ∀ (v : Input) (V : ℕ → UnitTorusOperator),
      V j-V i = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (V l)) →
      ∀ M, h.ActiveMajor z v V x (A^2*Real.sqrt t₀) i j M →
      let T := sandwich (h.faceContact (hi'.trans hj)) z v.2.1 (V i)
      let L := regularSize q A D C
      let E := regularError q A D C ε
      let H := Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1))
        (by norm_num : (0:ℝ) < 16)) T)
      let R := Real.sqrt (ε/(10*q.setup.δ))
      ‖h.insertedVector hj z v (V j) x‖ ≤ t₀*(H*L^2 + ‖T‖*(E*(2*L+E)) +
        (C/β)*(‖V j-V i‖*R + (∑ l ∈ I, priceAt s l * M l)*(C/β+R))) := by
  obtain ⟨I,hI,hI',hs,hp⟩ := hk
  refine ⟨I,hI,hI',hs,?_⟩
  intro v V he M hm
  exact (hp v V he M hm).trans
    (h.paired_price hj (hi'.trans hj) z v V hC ε _ hi'.le ht)
end Room

end Gauge
end Critical.Shield.Method.Vary
