import Critical.JointUniform

/-! The two-point version of the active mask estimate in §T:gauss.
An exceptional probability for each response row suffices. The exact
mass histories are computed on the same initial and auxiliary fields. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c v x S a : ℝ} {s : Plan β}
  (m : Method s.setup) (i : Cutoff) (r : Mesh s.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def badRate := 2*m.uniformRate switch_exists.choose + β

def RowControl (c v S a : ℝ) : Prop :=
  let F := m.decisionAt W φ i r B (matrixKinetic G hG) (matrixHeat G hG) hn
  ∀ k < r.k, ∀ y : UnitTorus, (supply P).real
    {z | r.t (k+1)*S^a*|v-c| < |F v k z y - F c k z y|} ≤ Real.exp (-m.badRate*N)

theorem decisionAt_measurable (c : ℝ) (k : ℕ) :
    Measurable (m.decisionAt W φ i r B (matrixKinetic G hG) (matrixHeat G hG) hn c k) :=
  ((m.rule W r (matrixHeat G hG) ⌊i.length⌋₊).paint r hn
    (original W φ i B c (matrixKinetic G hG))).meas k

theorem energy_of_rows (hl : 0 ≤ L) (hb : 0 < B) (hi : i.length ≤ 2*N)
    (ht : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20) (hx : |x| ≤ 2*β/1000)
    (ha : 0 ≤ a) (hs : 1 ≤ S) (hN : S ≤ N) (hs' : 4 ≤ β*S)
    (fit : Fits s.setup N ⌊i.length⌋₊ m.width.B) (hp : Principal (matrixKinetic G hG))
    (good : s.setup.Good N ⌊i.length⌋₊) (norms : Collar.normalized m)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    (ac : Alarm.Numbers W φ m L B N i c x hG)
    (av : Alarm.Numbers W φ m L B N i v x hG)
    (hrow : m.RowControl W φ i r hn hG c v S a) (k : ℕ) (hk : k < r.k) :
    let F := m.decisionAt W φ i r B (matrixKinetic G hG) (matrixHeat G hG) hn
    Integrable (fun z => maskEnergy (F v k z) (F c k z)) (supply P) ∧
      (∫ z, maskEnergy (F v k z) (F c k z) ∂(supply P)) ≤
        (r.t (k+1)*(S^a*Real.exp (-(β/4)*S))*|v-c|)^2 := by
  have hU := switch_exists.choose_spec
  have h₀ := m.decision_uniform W φ i r (matrixKinetic G hG) hn hG hl hb fit rfl hp good
    norms hc hv hU.1.le hU.2 hi ht (hs.trans hN) k hk
  have h₁ := sparse_energy (m.decisionAt_measurable W φ i r hn hG v k)
    (m.decisionAt_measurable W φ i r hn hG c k) (point_alarm av hn r k hk)
    (point_alarm ac hn r k hk) (hrow k hk) h₀
  exact ⟨h₁.1,h₁.2.trans (sparse_loss _ _ _ s.beta ha hs hN hs'
    (deviation_small r k hk hl hb hi ht hx))⟩

end Critical.Shield.Method
