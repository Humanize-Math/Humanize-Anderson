import PaperAlignment.SuppAe
import Critical.AnnulusBallRadius

/-! The two physical lengths need not agree. The earlier reading may
have any smaller length parameter, and any smaller localization ball. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance suppJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even
variable [StandardBorelSpace Ω] [Nonempty Ω]


def JointPrice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) : Prop :=
  ∀ C J : ℝ, ∃ κ > 0, ∀ v o : ℕ, ∀ᶠ A in atTop,
    ∀ a : Course (Space Ω) m, A ≤ a.i.length → AdmissibleRecord W φ q m 2 B J a →
    ∀ j < a.r.k, withinCap a P (C*a.i.variance) (j+1) →
    m.padding φ a.i a.r 0 ≤ κ*Real.sqrt (a.r.t (j+1)) →
    ∀ {H ρ : ℝ} {Z : (ℕ → Ω) → ℂ}, 0 ≤ H → AEStronglyMeasurable Z ν₀ →
    ρ ≤ Real.sqrt (a.r.t (j+1))*a.i.length^(-20:ℝ) →
    LocalPieces W 128 1 v o A ρ c H Z →
    ∀ {ι : Type} (I : Finset ι) (S : ι → Set (Space Ω)), (I.card:ℝ) ≤ A^o →
    (∀ i ∈ I, ∃ u, CellBad W φ a j u (S i)) →
    Bound ν₀ 128 ((⋃ i ∈ I, restore W ⁻¹' S i).indicator Z) ((A^v)⁻¹*H)

theorem earlier_joint_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → JointPrice W φ m B c := by
  filter_upwards [prefix_events W φ 2 (by norm_num) hu 128 hc] with B he
  intro q m d hh hδ C J
  obtain ⟨κ,hκ,h⟩ := he q m d hh hδ C J
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨κ,hκ,?_⟩
  intro v o
  filter_upwards [eventually_ge_atTop T,polynomial_union_ae W (by decide : 2 ≤ 128) hκ 1 v o]
    with A ha h
  intro a hn hr j hj hcap hpad H ρ Z hH hZ hρ hP ι I S hI he
  refine h hH hZ (ρ:=Real.sqrt (a.r.t (j+1))*a.i.length^(-20:ℝ))
    (c:=c) (pieces_mono hP hρ) I (fun i => restore W ⁻¹' S i) hI ?_
  intro i hi
  obtain ⟨u,hS⟩ := he i hi
  obtain ⟨hm,ht⟩ := hT _ (ha.trans hn) a rfl hr j hj hcap hpad u (S i) hS
  refine ⟨hm,?_⟩
  intro x
  have hp : 0 ≤ SmallBall.exponent 128 c := by unfold SmallBall.exponent; positivity
  have hw := (ht x).mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hκ.le)))
  exact le_trans hw (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hp)))

end Critical.Shield.Method
