import Critical.AnnulusFrozenEvents

/-! The enlarged events can still be priced by physical tests. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance annulusFrozenLooseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open scoped Topology
namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

def physicalLoose (j : ℕ) (x : UnitTorus) : Set (Space Ω) :=
  let t := r.t (j+1)
  let w := Real.sqrt t
  let b := m.prior W r a hn (original W φ i B c d) j
  {ω | ∃ y, dist y x ≤ 2*w ∧
    (m.H-2 ≤ (m.probes w).run b a t (m.C*n*w) ω y ∨
      Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*s.δ))}

variable {L B : ℝ} (r : Mesh s N (micro L B i)) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < n)
local notation "a₀" => matrixHeat G hG
theorem loose_physical {j : ℕ} (x : UnitTorus) :
    m.loose W φ i r B c d (a₀) hn j x ⊆ m.physicalLoose W φ i r B c d (a₀) hn j x :=
  fun _ h => h

theorem UpperEvents.physical_joint {K : ℝ} (z : m.UpperEvents W φ i r B c d (a₀) hn K)
    {j l : ℕ} (hj : j < r.k) (hl' : l < r.k)
    (p : Fin (r.tiles j).n) (q : Fin (r.tiles l).n)
    (hd : K*Real.sqrt (r.t (max j l+1)) < dist ((r.tiles j).center p) ((r.tiles l).center q)) :
    (supply P).real (m.active W φ i r B c d (a₀) hn j p ∩ m.active W φ i r B c d (a₀) hn l q) ≤
      (supply P).real (m.physicalLoose W φ i r B c d (a₀) hn j ((r.tiles j).center p)) *
      (supply P).real (m.physicalLoose W φ i r B c d (a₀) hn l ((r.tiles l).center q)) :=
  z.joint hj hl' p q hd

end Method
end Critical.Shield
