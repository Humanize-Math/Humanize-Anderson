import Critical.ContactNoise
import Critical.AlarmMoveTest

/-! Identification and translation of all fully inserted masks using
the same finite prefix of the field sequence. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

open Alarm

private theorem coincide_full {k : ℕ} (hk : k ≤ j) (u : Space Ω) :
    ((m.replay r a j n).paint r hn (base i B c d j)).m k (m.data W φ i r j u) =
      ((m.rule W r a n).paint r hn (original W φ i B c d)).m k u := by
  have he := m.same_start W φ i r B c d a hn j k hk u
  let v := m.data W φ i r j u
  let p := m.startAt i r B c d a hn j k
  let b := m.prior W r a hn (original W φ i B c d) k
  have hh : (m.test r a n k p).F v = (m.test r a n k b).F u := by
    change p.A v = b.A u at he
    funext y
    simp only [test,Frozen.guarded,Probes.run,he]
  rw [Rule.equation,Rule.equation]
  ext z
  change ψ ((m.test r a n k p).smooth m.d _ v z + j₀ (jitter r j n k (m.data W φ i r j u) z)) =
    ψ ((m.test r a n k b).smooth m.d _ u z + j₀ (m.input W r n k u z))
  rw [m.jitter_data W φ i r j hk,Choice.smooth,Choice.smooth]
  simp only [hh]

theorem full_replay {k : ℕ} (hk : k ≤ j) (u : Space Ω) :
    (m.staged i r B c d a hn j k).K (fun _ => true) (m.data W φ i r j u) =
      (m.live W φ i r B c d a hn k).K (fun _ => true) u := by
  let f := (m.replay r a j n).paint r hn (base i B c d j)
  let g := (m.rule W r a n).paint r hn (original W φ i B c d)
  exact (f.full r hn (base i B c d j) k _).trans
    ((congrArg Screen.multiplication (m.coincide_full W φ i r B c d a hn j hk u)).trans
      (g.full r hn (original W φ i B c d) k u).symm)

theorem replay_shift (z : UnitTorus) (u : Tape j) (k : ℕ)
    (h : MovingProbes m) (hd : Transports z d.D d.D) :
    (m.staged i r B c d a hn j k).K (fun _ => true) (move z u) =
    torusTranslateOperator z ((m.staged i r B c d a hn j k).K (fun _ => true) u) := by
  let T := m.replay r a j n
  let l := m.staged i r B c d a hn j k
  let b := m.startAt i r B c d a hn j k
  let e : Cells.Mask (r.tiles k).n := fun _ => true
  have hc (v : Tape j) : l.K e v = Screen.multiplication (T.m k b v) :=
    T.change r hn (base i B c d j) k v
  change l.K e _ = torusTranslateOperator z (l.K e _)
  rw [hc,hc]
  exact ShortTest.ShiftLayers.mask z (h.jittered (n := n) r a j k b z u
    (h.replay r a hn j i B c d z u hd k).2)

end Critical.Shield.Method
