import PaperAlignment.PrefixWidth
import Critical.AlarmScaleOutside

/-! A spatially separated insertion has exponentially small effect at every allowed external heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance thinCrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

theorem peeled_crossing_σ {δ : ℝ} (hd : 0 < δ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {t : ℝ} (ht : 0 < t), t = σₕ*w^2 →
    ∀ {d : Kinetic} {a : RealAxis.HeatSymbol} {G : KineticMatrix}
      (hG : matrixCube G (1/8)), d = matrixKinetic G hG → a = matrixHeat G hG →
    ∀ (p q : Medium a d (w^2) δ), Decay.Prepared p.U w heatCost → Decay.Prepared q.U w heatCost →
    ∀ (x y : UnitTorus),
      let Y := heat ht p (x,y) - heat ht q (x,y)
      w^6*|Y| ≤ B ∧ ∀ R : ℝ, 0 < R →
        (∀ f, Inside f x (48*(R*w)) → p.U f = q.U f) → w^6*|Y| ≤ B*Real.exp (-(b*R)) := by
  have ha := ζ₀.pos
  have ht₀ : DiagonalTail (σₕ) (σₕ) := diagonal_tail ha _
  obtain ⟨C,γ,_,hγ,hb⟩ := ht₀.sources ha
  obtain ⟨κ,hκ,hloc⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  let A := 2*entryCost δ C κ
  let b := min κ γ/64
  have hp : 0 < b := by unfold b; positivity
  have hA : 0 ≤ A := by unfold A entryCost; positivity
  refine ⟨A,b,hA,hp,?_⟩
  intro w hw hu hπ t ht he d a G hG hd' ha' p q hp' hq' x y Y
  subst d a
  have hs : σₕ*w^2 = t := by rw [he]
  have ht' : 4*t ≤ 1 := by rw [he]; linarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ hw.le hu (n := 2)) ha.le,ζ₀.bound]
  have hsrc := hb hw hu hπ ht hs.le hs.ge ht' hG
  have hl := hloc hw hu hπ hG p hp'
  have hr := hloc hw hu hπ hG q hq'
  constructor
  · refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hw.le 6)).trans ?_
    rw [mul_add]
    refine (add_le_add (off_diagonal hsrc hw hu hd hκ p hl x y)
      (off_diagonal hsrc hw hu hd hκ q hr x y)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hA (edge_le_one hp hw x y))
    unfold A edge b
    rw [neg_mul]
    ring
  intro R hR heq
  have hf : FormError (ham p) (ham q) (w^2) 0 (testing (48*(R*w)) x) := by
    intro f h
    have hu : ham p f = ham q f := by
      change (matrixKinetic G hG).D f + p.U f = (matrixKinetic G hG).D f + q.U f
      rw [heq _ h]
    rw [Screen.form,Screen.form,hu,sub_self,abs_zero,mul_zero,zero_mul]
  have hh' := difference (y := y) hsrc hw hu hd hκ p q hl hr hR le_rfl hf
  rw [mul_zero,add_zero] at hh'
  exact hh'.trans_eq (by unfold A b; ring_nf)

end Critical.Shield.Alarm.OffBall.Source
