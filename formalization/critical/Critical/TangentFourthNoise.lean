import Critical.TangentFourthLift
import Critical.OriginJetWave
import Critical.TangentFourthDefect

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary.Gauge.Shot (liftOp Paid excess jetCost)
variable {U : Ω → Op} {D J L T g c d : ℝ} {S : Set Ω}

def short (S : Set Ω) (U X Y : Ω → Op) (z : Ω) : I → ℝ :=
  S.indicator (fun z => entry (U z*(1+X z)) (1+X z)) z -
    (2:ℝ) • entry (U z*Y z) 1

def shortFee (w C D A B T J L R s : ℝ) :=
  2*(16*C*T)+squareFee w D A B T J L R + 2*(16*J*Real.sqrt s)

theorem short_charge (hw : 0 < w) (hd : 0 ≤ D)
    (hc : ∀ z d, Modulation.bracket (shift d) (U z) = 0)
    (hs : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hx : Rows P E 2 4 w A X)
    (hy : Rows P E 2 4 w B Y)
    (ht : Rows P E 2 4 w T (fun z => X z-Y z))
    (hu : Rows P E 2 4 w C U)
    (hj : Rows P E 2 4 w J (fun z => U z*Y z))
    (hl : ∀ z, ‖X z‖ ≤ L)
    (he : Paid P (excess D U) R) (hS : MeasurableSet S) :
    Fourth P E w (shortFee w C D A B T J L R ((μ).real Sᶜ)) (short S U X Y) := by
  have ha := square_charge hw hd hc hs hx hy ht hj hl he
  have hb : Fourth P E w 0 (fun z => entry (U z) 1) :=
    Fourth.constant (fun z => entry_constant _ (hc z))
  have hh := ((((hb.add ((hu.fourth hw.le ht).scale 2)).add ha).shut S).sub
    ((hj.hot hw.le hS.compl).scale 2))
  rw [zero_add,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  refine hh.transfer (.of_forall fun z => ?_)
  by_cases hz : z ∈ S
  · simp [short,hz]
    exact (entry_linear (U z) (X z) (Y z) (hs z)).symm
  · simp [short,hz]

variable {φ : UnitTorusMollifier} {i : Cutoff} {a : Contact Ω δ}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

theorem Charges.noise (h : Charges φ W i a E g c w A T) (hw : 0 < w)
    (ht : 0 < T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hm : |c-1| ≤ d*T/a.S) (hs : Steady P E 4 w (B*a.S) a.G)
    (hl : ∀ z, ‖liftOp a z‖ ≤ L)
    (ψ : UnitTorusMollifier) (hi : i.ε * ψ.radius < 1 / 2)
    {Q : KineticMatrix} (hQ : matrixCube Q (1/8)) (hD : 0 ≤ D)
    (he : Paid P (excess D (freeNoise ψ W i g)) R) (hS : MeasurableSet S)
    (hT : T = amplitudeSq i a.S g) :
    let F := liftFactor φ A B d
    Fourth P E w (shortFee w (jetCost ψ i g) D ((F+A)*Real.sqrt T) (A*Real.sqrt T) (F*T)
        (Real.sqrt (noiseCost ψ)*Real.sqrt T/a.S*(A*Real.sqrt T)) L R ((μ).real Sᶜ))
      (short S (freeNoise ψ W i g) (liftOp a) (direct φ W i a g)) := by
  intro F
  have hj := h.wave.retest (E := E) ψ i hQ hi a.positive g
  rw [← hT] at hj
  have hc : ∀ z d, Modulation.bracket (shift d) (freeNoise ψ W i g z) = 0 :=
    fun z d => free_commutes d ψ W i g z
  refine short_charge hw hD hc ?_ (h.lift hw.le ht ha hb hd hm hs) h.wave.rows
    (h.remainder hw.le ht ha hb hd hm hs)
    (Rows.commuting (by decide) hw.le (Real.sqrt_nonneg _) hc ?_) hj hl he hS
  · intro z u v
    rw [freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr (ψ.sample_real W i.ε z x))]
  · intro k
    exact of_tested (free_test k ψ W i hi g)


end Critical.Trajectory.FirstContact.Outer.Block

