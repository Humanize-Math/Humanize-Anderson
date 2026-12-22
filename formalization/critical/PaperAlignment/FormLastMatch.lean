import PaperAlignment.FormLastTape

/-! The shorter tape already determines the Hamiltonian after its last impulse. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance lastMatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method
local instance lastMatchTopo : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {β N τ n w δ : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable {a d}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

theorem post_snapshot_match {t : ℝ} (p : Tape j → Medium a d t δ)
    (hu : ∀ u, (p u).U = (m.startAt i r B c d a hn j (j+1)).V u)
    (z : Space Ω) (b : Stage a ((m.live W φ i r B c d a hn (j+1)).start.A z) t δ) :
    let V := (m.live W φ i r B c d a hn (j+1)).start.V z;
    -V + V * b.R * V = (p (m.data W φ i r j z)).effective := by
  intro V
  let u := m.data W φ i r j z
  have he : (p u).U = V := by
    rw [hu]
    unfold V u
    exact m.same_potential W φ i r B c d a hn j z j le_rfl (fun _ => true)
  have he' := snapshot_inverse (z := u) (m.startAt i r B c d a hn j (j+1)) (p u)
    (m.base_ref i r B c d a hn j (j+1)) (hu u)
  unfold u at he'
  have hs : (m.startAt i r B c d a hn j (j+1)).A (m.data W φ i r j z) =
      (m.live W φ i r B c d a hn (j+1)).start.A z :=
    m.same_sample W φ i r B c d a hn j z (fun _ => true)
  rw [hs] at he'
  have hr : b.R = (p u).step.R := b.eqn.unique he'
  change -V + V*b.R*V = (p u).effective
  rw [Medium.effective,← he,hr]

end Critical.Shield.Alarm
