import Critical.TangentStartTransfer
import Critical.AlarmMassPair
import Critical.TangentFourthSchur

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockContactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Shield (testing)
open Decay

variable {Ω : Type} [MeasurableSpace Ω]

private theorem shell_off (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : ∀ (x : UnitTorus) (R : ℝ) (u : H),
      ‖Decay.weight (shell x w κ R) (M u)‖ ≤ 2/δ*w^2*‖Decay.weight (shell x w κ R) u‖) {f : H} (hf : Inside f y w) (x : UnitTorus) (C : ℝ) :
    ‖restrictedTorusL2 (testing (C*w) x) measurableSet_closedBall (M f)‖ ≤
      w^2*localGreen δ κ C * Real.exp (-(2*κ/3)*(dist x y/w)) * ‖f‖ := by
  let R := dist x y - (C+1)*w
  let ψ := Decay.shell y w κ R
  have he : ∀ z ∈ testing (C*w) x, 0 ≤ ψ z := by
    intro z hz
    refine (shell_zero y hw hu hk.le _ z ?_).symm.le
    change dist z x ≤ C*w at hz
    unfold R
    linarith only [hw,hz,dist_triangle x z y,dist_comm x z]
  have hc : ∀ z ∈ testing w y, ψ z ≤ 1+κ*(1+2*Real.pi)-(2*κ/3)*(R/w) := by
    intro z hz
    have hl := (screeningDistanceWeight_bounds y z hw hu hk.le).2
    have hh : screeningDistanceWeight y w κ z ≤ κ*(1+2*Real.pi) := by
      have hh : dist z y ≤ w := hz
      refine (hl.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)) w)
        (by positivity : 0 ≤ κ/w))).trans_eq ?_
      field_simp
      ring
    exact (cap_bound (screeningDistanceWeight y w κ z - (2*κ/3)*(R/w))).trans
      (by linarith only [hh])
  have hh := norm_restricted_le_of_exponentialWeight ψ measurableSet_closedBall he (M f)
  rw [neg_zero,Real.exp_zero,one_mul] at hh
  refine (hh.trans (ht y R f)).trans ((mul_le_mul_of_nonneg_left
      (norm_exponentialWeight_source_le ψ hc f hf) (by positivity)).trans_eq ?_)
  rw [show R/w = dist x y/w-(C+1) by unfold R; rw [sub_div,mul_div_cancel_right₀ _ hw.ne'],
      show 1+κ*(1+2*Real.pi)-(2*κ/3)*(dist x y/w-(C+1)) =
        (1+κ*(1+2*Real.pi)+(2*κ/3)*(C+1)) + -(2*κ/3)*(dist x y/w) by ring,Real.exp_add]
  unfold localGreen
  ring



structure Oscillates (w A : ℝ) (M : Op) : Prop where
  positive : 0 ≤ A
  bound : ∀ ds : List I, ds.length ≤ 4 →
    ‖bracketList ds M‖ ≤ A*w^ds.length*tariff ds

private theorem uniform (hd : 0 < δ) (hk : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ M : Op,
    (∀ (x : UnitTorus) (R : ℝ) (u : H),
      ‖Decay.weight (shell x w κ R) (M u)‖ ≤ 2/δ*w^2*‖Decay.weight (shell x w κ R) u‖) →
      Oscillates w (C*w^2) M := by
  obtain ⟨D,hD,hh⟩ := bracket_bound (show 0 < 2*κ/3 by positivity) 4
  have hb := green_nonneg hd κ 1
  refine ⟨D*localGreen δ κ 1,by positivity,?_⟩
  intro w hw hu M ht
  have hm : Tail w (2*κ/3) (w^2*localGreen δ κ 1) M := by
    refine ⟨by positivity,?_⟩
    intro x y u v hx hy
    have he := shell_off hw hu hd hk ht hx y 1
    rw [one_mul,dist_comm y x] at he
    rw [← inner_conj_symm,Complex.norm_conj,mul_comm _ ‖v‖]
    exact (inside_inner hy).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  refine ⟨by positivity,?_⟩
  rw [show D*localGreen δ κ 1*w^2 = D*(w^2*localGreen δ κ 1) by ring]
  exact hh hw hu hm

private theorem free_rate {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧ 4*a*κ ≤ b ∧ (a*κ)^2*(6+d) ≤ 1/2 := by
  let c := b / (4*a+1)
  let e := Real.sqrt (1/(2*(a^2*(6+d)+1)))
  let κ := min c e
  have hc : 0 < c := by unfold c;positivity
  have he : 0 < e := by unfold e;positivity
  have hk : 0 < κ := lt_min hc he
  have h₀ : κ*(4*a+1) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_left c e)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c e) 2
  rw [show e^2 = 1/(2*(a^2*(6+d)+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [h₀,hk],by nlinarith only [hm,sq_nonneg κ]⟩


theorem free_brackets :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      Oscillates w (C*w^2) (y.a.shortGreen y.s) := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := free_rate hA hb hM
  obtain ⟨C,hC,hh⟩ := uniform (δ := 1) zero_lt_one hκ
  refine ⟨C,hC,?_⟩
  intro w hw hu hπ G hG y hy ht
  refine hh hw hu (y.a.shortGreen y.s) ?_
  rw [← Shield.Spatial.green_eq,ht,hy]
  rw [div_one]
  intro x R u
  have hh : A*κ/w*w = A*κ := div_mul_cancel₀ _ hw.ne'
  exact Contact.free_weight hG (hg x hw hκ.le R) hw (he hG hw hu hπ)
    (by rw [mul_assoc (4:ℝ),hh,← mul_assoc];exact h₁) (by rw [hh];exact h₂) u


theorem resolved_brackets (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      ∀ z, Prepared (y.b.V z) w B → Oscillates w (C*w^2) (y.G z) := by
  obtain ⟨κ,hk,hh⟩ := matrix_transfer hd hb
  obtain ⟨C,hC,h⟩ := uniform hd hk
  refine ⟨C,hC,?_⟩
  intro w hw hu hπ G hG y hy ht z hz
  exact h hw hu (y.G z) (hh hw hu hπ hG (y.medium hG z hy ht) hz)

end Critical.Trajectory.FirstContact.Outer.Block

