import Critical.LoopMatchedMode
import Critical.OriginSize

/-! Initial kinetic readings in the matched logarithmic direction.
In particular the unprojected constant part need not be bounded. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology PAM4D FixedMass Modes TwoLoop TwoLoop.Return
open Difference Radii
set_option maxHeartbeats 370000
variable {N A L θ g t C H J ℓ M w a ε τ B : ℝ} {φ : UnitTorusMollifier}
variable {Q : KineticMatrix} {d : Grid 4}

theorem difference_bound (hb : 0 < B) (hc : 0 ≤ C)
    (h : Matched φ ε τ ℓ Q d B) (hs : Small t g ℓ) (hl : t/2 ≤ ℓ)
    (hw : |w| ≤ (2+C)*(g^2)^2) :
    |g^2*readJet φ ε τ Q d+w*read φ ε τ Q d| ≤ (6+C)*B*g^2*(t^2)⁻¹ := by
  have ht := zero_lt_one.trans_le hs.unit
  have hh := zero_lt_one.trans_le hs.lower
  have hj : |readJet φ ε τ Q d| ≤ 4*B*(t^2)⁻¹ := by
    refine h.speed.trans ((div_le_div_of_nonneg_left hb.le
      (show 0 < (t/2)^2 by positivity)
      (pow_le_pow_left₀ (by positivity) hl 2)).trans_eq ?_)
    field_simp
    ring
  have hr : |read φ ε τ Q d| ≤ B*t^8 := by
    refine h.size.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    exact (pow_le_pow_left₀ hh.le hs.upper 4).trans_eq (pow_mul t 2 4).symm
  have hu : |w| * |read φ ε τ Q d| ≤ (2+C)*B*g^2*(t^2)⁻¹ := by
    refine (mul_le_mul hw hr (abs_nonneg _) (by positivity)).trans ?_
    rw [show (2+C)*(g^2)^2*(B*t^8) = (2+C)*B*g^2*(g^2*t^8) by ring]
    exact mul_le_mul_of_nonneg_left (hs.shrink (by decide : 8+2 ≤ 30)) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hj (sq_nonneg g)) hu).trans_eq (by ring)

def ShortTests (F : Grid 4 → ℝ) (M : ℝ) : Prop :=
  ∀ d : Grid 4, Short d → |2*F 0 - F d - F (-d)| ≤ M

theorem ShortTests.project {F : Grid 4 → ℝ} (h : ShortTests F M) :
    ‖Match.project F‖ ≤ M := by
  have he (i j : Fin 4) : |Physical.diff F i j| ≤ M/2 := by
    let d := direction i j
    have hu := zero_lt_one.trans_le unit_range.1
    have hs : Short d := (direction_bound i j).trans (by norm_num)
    have hh := h d hs
    change |(F 0-(F d+F (-d))/2)/unit| ≤ M/2
    rw [abs_div,abs_of_pos hu]
    refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh]
  have hi (i j : Fin 4) : |Physical.matrix F i j| ≤ M := by
    have ha := he i j
    have hb := he i i
    have hc := he j j
    simp only [Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
    split
    · linarith only [hb,abs_nonneg (Physical.diff F i i)]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact hi (Match.indices.symm i).1.1 (Match.indices.symm i).1.2

theorem kinetic_modes (φ : UnitTorusMollifier) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ {A θ L g w : ℝ} {Q : KineticMatrix},
    Fit N A θ → A ≤ L → L ≤ A+1 → 0 < g → g^2*N ≤ 64 →
    matrixCube Q (2/Real.sqrt N) → |w| ≤ (2+C)*(g^2)^2 →
    let ε := Real.exp (-L)
    let τ := (ε*stretch N A θ L)^2
    ModesAt φ ε τ Q g w ∧ ShortTests (mode φ ε τ Q g w) (B*g^2*N^(-1/50:ℝ)) ∧
      ‖Match.project (mode φ ε τ Q g w)‖ ≤ B*g^2*N^(-1/50:ℝ) := by
  obtain ⟨B,hB,h⟩ := Difference.matched φ
  refine ⟨(6+C)*B,by positivity,?_⟩
  filter_upwards [h,eventual_modes φ,grows.eventually (eventually_ge_atTop (16:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1))] with N hN hv h₁ h₂
  intro A θ L g w Q p hl hu hg hq hQ hw ε τ
  let ℓ := stretch N A θ L
  have hn := zero_lt_one.trans p.positive
  have hL := p.low.trans hl
  have hs : Small (root N) g ℓ := small p hl hu h₁ h₂ hg hq
  have ht := zero_lt_one.trans_le hs.lower
  have hm : ModesAt φ ε τ Q g w := hv hL (sq_pos_of_pos (mul_pos (Real.exp_pos _) ht)) hQ
  have hr : ℓ^8 ≤ Real.sqrt N := by
    rw [← fifty hn]
    exact (pow_le_pow_left₀ ht.le hs.upper 8).trans
      ((pow_mul (root N) 2 8).ge.trans (pow_le_pow_right₀ hs.unit (by decide : 2*8 ≤ 50)))
  have hh : ShortTests (mode φ ε τ Q g w) ((6+C)*B*g^2*N^(-1/50:ℝ)) := by
    intro d hd
    have h' := hN hL hs.lower hr hQ hd
    rw [hm.delta h',← square hn]
    exact difference_bound hB hc h' hs (p.stretch_range hl hu).1 hw
  exact ⟨hm,hh,hh.project⟩

end Critical.Tangent.Origin
