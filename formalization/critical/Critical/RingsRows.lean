import Critical.RingsCluster
import Critical.JointCloudCost
import Critical.JointCount
import Critical.AlarmMorreyPast

/-! No local exclusion is needed for either the first or the second
test. The variational infima and the compressed probes are treated
together using the same two counts of activated sites. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance ringsRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ ξ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

variable {x v K a : ℝ} {p J : ℕ}

def Counted (c K : ℝ) (J p : ℕ) (z : Space Ω) : Prop :=
  let F := m.masksAt W φ i b (matrixKinetic G hG) (matrixHeat G hG) hn c z
  m.cloud b F ⌊i.length⌋₊ (spread i J p) J ∧
    m.packed W φ i b hn hG c (i.length^(packingPower J p+1)) K z

theorem counted_cluster (norms : Collar.normalized m) (hw : Rings.Wide q.setup J p K N)
    (hcomp : m.Compressed W φ (2*J) N)
    (hl : 0 ≤ L) (hb : 0 < B) (hN : 2 ≤ N)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    (hp : Principal (matrixKinetic G hG))
    (h₁ : (Alarm.physical W φ m L B N i c x hG hn b).Origin W φ L B)
    (h₂ : (Alarm.physical W φ m L B N i v x hG hn b).Origin W φ L B)
    {z : Space Ω} (h : m.Counted W φ i b hn hG c K J p z)
    (h' : m.Counted W φ i b hn hG v K J p z) :
    m.MixedCluster W φ i b (matrixKinetic G hG) (matrixHeat G hG) hn c v N
      (spread i J p) (2*J) z := by
  have hi : N ≤ i.length := h₁.start.low
  have hN' : 0 < N := by linarith only [hN]
  have hd : 1 ≤ spread i J p :=
    one_le_pow₀ (one_le_pow₀ (by linarith only [hi,hN] : 1 ≤ i.length))
  refine ⟨m.no_chain b _ _ hn hd h'.1 h.1,?_⟩
  intro k hk w he
  have hm : |w-1| ≤ L/i.ε^2 := by rcases he with rfl|rfl <;> assumption
  have h₃ : (Alarm.physical W φ m L B N i w x hG hn b).Origin W φ L B := by
    rcases he with rfl|rfl <;> assumption
  obtain ⟨⟨u⟩,ε,h₀,h₄,h₅⟩ := hcomp i b hG hn hi hl hb hm hp k hk z N hN' le_rfl
  let D := matrixKinetic G hG
  let a := matrixHeat G hG
  let d := Seed.sample φ (Seed.copy W 0) B i w D
  let f := (m.rule W b a ⌊i.length⌋₊).paint b hn d
  let A := (m.live W φ i b B w D a hn k).start.A z
  let g : Rings.Layered A q.setup.M ⌊i.length⌋₊ k :=
    Rings.layered φ (Seed.copy W 0) hG B i w f b hn z k
  have low : ∀ {τ : ℝ}, 0 < τ → τ ≤ b.t (k+1) →
      Screen.Lower a (Screen.form A) τ (10*q.setup.δ) :=
    fun {_} ht hu => h₃.preceding z k hk ht hu
  have ha : Frozen.Above a (sensorRef q.setup a) := Allowed.above (Or.inr rfl)
  have low' : ∀ {τ : ℝ}, 0 < τ → τ ≤ b.t (k+1) →
      Screen.Lower (sensorRef q.setup a) (Screen.form A) τ (10*q.setup.δ) :=
    fun {_} ht hu => ha.lower ht (low ht hu)
  exact ⟨Rings.ray_sparse i b hn _ _ (sensorRef q.setup a) _ hw hi hk h'.2 h.2 g low' u,
    Rings.sparse m i b hn (sensorRef q.setup a) _ _ norms hw.1 hi hk h'.2 h.2 g low' u h₀ h₄ h₅⟩

def Typical (c K : ℝ) (J p : ℕ) : Prop :=
  (supply P).real {z | ¬m.Counted W φ i b hn hG c K J p z} ≤ Real.exp (-m.badRate*N)/2

theorem counted_rows (norms : Collar.normalized m) (hw : Rings.Wide q.setup J p K N)
    (hcomp : m.Compressed W φ (2*J) N)
    (hl : 0 ≤ L) (hb : 0 < B) (hN : 2 ≤ N)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    (hp : Principal (matrixKinetic G hG))
    (h₁ : (Alarm.physical W φ m L B N i c x hG hn b).Origin W φ L B)
    (h₂ : (Alarm.physical W φ m L B N i v x hG hn b).Origin W φ L B)
    (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B) (good : q.setup.Good N ⌊i.length⌋₊)
    (hsize : m.width.B ≤ m.C*(⌊i.length⌋₊:ℝ))
    (hS : m.mixedCost switch_exists.choose*(1+b.k*q.M) ≤ N^2)
    (ha : Ladder.price (2*J) ≤ a)
    (h : m.Typical W φ i b hn hG c K J p)
    (h' : m.Typical W φ i b hn hG v K J p) : m.RowControl W φ i b hn hG c v N a := by
  intro k hk y
  refine (measureReal_mono ?_).trans (((measureReal_union_le _ _).trans
    (add_le_add h h')).trans_eq (add_halves _))
  intro z hz
  by_cases hu : m.Counted W φ i b hn hG c K J p z
  · right
    intro hu'
    have hgood := m.counted_cluster W φ i b hn hG norms hw hcomp hl hb hN hc hv hp h₁ h₂ hu hu'
    have hz' : b.t (k+1)*N^a*|v-c| < |m.decisionAt W φ i b B (matrixKinetic G hG)
        (matrixHeat G hG) hn v k z y - m.decisionAt W φ i b B (matrixKinetic G hG)
        (matrixHeat G hG) hn c k z y| := hz
    apply not_le_of_gt hz'
    refine (m.mixed_bound W φ i b (matrixKinetic G hG) hn hG hsize hl hb fit rfl hp good
      norms hc hv hN hS hgood k hk y).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hN]) ha)
      (b.pos _).le) (abs_nonneg _)
  exact Or.inl hu

end Critical.Shield.Method

