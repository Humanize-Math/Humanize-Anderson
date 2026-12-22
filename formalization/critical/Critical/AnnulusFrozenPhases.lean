import Critical.RadialPhases
import Critical.AnnulusFrozenPath
import Critical.TransitLockedFlow

/-! Continuity survives the entire mesh of inserted corrections,
even when the principal matrix and the reference both vary. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance annulusFrozenPhasesUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annulusFrozenPhasesSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


namespace Path
open VaryMass Method

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β} (m : Method s)
  (r : Mesh s N τ) (hn : 0 < n) {D : Set ℝ} (p : Path D)

theorem locked_amplitude (n : ℝ) (j : ℕ) {b : ℝ → Sample (Space Ω)} (z : Space Ω)
    (he : ∀ x ∈ D, (b x).ref.D = (p.ref x).D)
    (hc : ContinuousOn (fun x => (b x).V z) D)
    (hg : ∀ x ∈ D, Screen.Lower (p.symbol x) (Screen.form ((b x).A z))
      (r.t (j+1)) (10*s.δ)) :
    ContinuousOn (fun x => m.rawAmplitude W r (Locked.symbol s (p.symbol x)) n j (b x) z) D := by
  refine mask_cont (fun x => m.rawTest r (Locked.symbol s (p.symbol x)) n j (b x)) m.d
    (Real.sqrt_pos.mpr (r.pos (j+1))) (m.input W r n j) z ?_
  intro y
  exact Frozen.path_cont p (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small z he hc hg _ (r.pos _) _ _ _ _ _

theorem locked_phases (d : ℝ → Sample (Space Ω)) (z : Space Ω)
    (he : ∀ x ∈ D, (d x).ref.D = (p.ref x).D)
    (hc : ContinuousOn (fun x => (d x).V z) D)
    (hg : ∀ x ∈ D, ∀ l < r.k, Screen.Lower (p.symbol x)
      (Screen.form ((VaryMass.phase r hn (Locked.rule W m r (p.symbol x) n) (d x) l).A z))
      (r.t (l+1)) (10*s.δ))
    {j : ℕ} (hj : j ≤ r.k) :
    ContinuousOn (fun x => (VaryMass.phase r hn (Locked.rule W m r (p.symbol x) n) (d x) j).V z) D := by
  let f (x : ℝ) := Locked.rule W m r (p.symbol x) n
  induction j with
  | zero => exact hc
  | succ j ih =>
    let b (x) := VaryMass.phase r hn (f x) (d x) j
    have hu : ContinuousOn (fun x => (b x).V z) D := ih (Nat.le_of_succ_le hj)
    have hh (x) : (b x).ref = (d x).ref := (f x).principal r hn (d x) j
    have ha := p.locked_amplitude W m r n j z (b := b) (fun x hx => by rw [hh]; exact he x hx)
      hu (fun x hx => hg x hx j hj)
    obtain ⟨T,ht⟩ := advance r hn f d j z
    have hk : ContinuousOn (fun x => Screen.multiplication ((f x).m j (b x) z)) D :=
      multiplication_cont.comp_continuousOn ha
    have hT : Continuous (fun K => Screen.correction s.M (r.t (j+1)) T K) := by
      unfold Screen.correction
      fun_prop
    exact (hu.add (hT.comp_continuousOn hk)).congr (fun x _ => ht x)

end Path

end Critical.Shield.VaryMatrix
