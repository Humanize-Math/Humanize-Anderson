import PaperAlignment.PowerLensPrefixBase
import PaperAlignment.PowerCrudeJet
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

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

namespace Room

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar
open Board
set_option Elab.async false
set_option maxRecDepth 3700
variable {l : ℕ}

variable (W) in
theorem prefix_sample (ψ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi : i ≤ l) :
    ∀ᵐ z ∂(ν₀).prod ν₀,
      ψ.sample (Seed.copy W i) ε (prefixJoin l z) = ψ.sample (Seed.copy W i) ε z.1 := by
  have hc := Seed.copy_sample W ψ i hε
  filter_upwards [(prefixJoin_law P l).quasiMeasurePreserving.ae hc,
    Measure.quasiMeasurePreserving_fst.ae hc] with z hz ht
  exact hz.trans ((show ψ.sample W ε (prefixJoin l z i) = ψ.sample W ε (z.1 i)
    by simp [prefixJoin,hi]).trans ht.symm)

theorem prefix_raw (l : ℕ) :
    ∀ᵐ z ∂(ν₀).prod ν₀, h.raw (prefixJoin l z) = h.raw z.1 := by
  filter_upwards [prefix_sample W φ h.data.i.positive (Nat.zero_le l)] with z hz
  simp only [raw,noise,hz]

theorem prefix_tape (hj : j < l) :
    ∀ᵐ z ∂(ν₀).prod ν₀, m.restoredTape W φ h.data.i s.grid j (prefixJoin l z) =
      m.restoredTape W φ h.data.i s.grid j z.1 := by
  have he (i : Fin (j+2)) :
      ∀ᵐ z ∂(ν₀).prod ν₀, m.restoredTape W φ h.data.i s.grid j (prefixJoin l z) i =
        m.restoredTape W φ h.data.i s.grid j z.1 i := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero =>
      simp only [Method.restoredTape,Function.comp_apply,Method.data,Method.entry,restore_field]
      exact prefix_sample W φ h.data.i.positive (Nat.zero_le l)
    | succ i =>
      exact prefix_sample W m.d.φ (Real.sqrt_pos.mpr (s.grid.pos (i+1))) (by omega)
  filter_upwards [ae_all_iff.mpr he] with z hz
  exact funext hz

include h in
theorem prefix_potential (hj : j ≤ l) :
    ∀ᵐ z ∂(ν₀).prod ν₀, s.potentialAt j w (prefixJoin l z) = s.potentialAt j w z.1 := by
  cases j with
  | zero =>
    filter_upwards [prefix_sample W φ h.data.i.positive (Nat.zero_le l)] with z hz
    rw [h.potential,h.potential]
    change -initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
      (Resampling.field φ (Seed.copy W 0) h.data.i (restore W (prefixJoin l z))) =
      -initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
      (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z.1))
    rw [restore_field,restore_field,hz]
  | succ k =>
    have he (z : ℕ → Ω) : (h.play k (k+1)).V (m.restoredTape W φ h.data.i s.grid k z) =
        s.potentialAt (k+1) w z := by
      rw [h.potential]
      exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 k (restore W z) k le_rfl (fun _ => true)
    filter_upwards [h.prefix_tape (show k < l from hj)] with z hz
    rw [←he,←he z.1,hz]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
