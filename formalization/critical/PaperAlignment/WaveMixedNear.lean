import PaperAlignment.WaveMixedDecay

/-! The mixed heat rows on two samples with matching local forms. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveMixedNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

variable {H c : ℝ}


theorem mixed_near_samples (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ C M b : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact (Space Ω) β) (d : Reference y), y.a = matrixHeat G hG → y.S = w^2 →
      ∀ ω ν : Space Ω, Prepared (y.b.V ω) w B → Prepared (y.b.V ν) w B →
      ∀ {x z : UnitTorus} {R ε : ℝ}, dist x z ≤ R/256 → 0 ≤ ε →
      FormError (y.b.A ω) (y.b.A ν) (w^2) ε (testing (R/4) x) →
      ‖mixedRead d ω (x,z) -
        mixedRead d ν (x,z)‖ ≤ C*Real.exp (-(b*(R/w))) + M*ε := by
  obtain ⟨κ,hκ,hl⟩ := changed_localize (Ω := Ω) hd hB
  obtain ⟨C,γ,hC,hγ,hc⟩ := mixed_rows (Ξ:=Space Ω) β
  refine ⟨4*readingCost (β/2) C κ,16*C^2/(β/2)^2,min κ γ/256,
    by unfold readingCost; positivity,by positivity,by positivity,?_⟩
  intro w hw hu hπ G hG y d ha ht ω ν hp hq x z R ε hz he hf
  let p := d.changed.medium hG ω ha ht
  let q := d.changed.medium hG ν ha ht
  have hr : R/w/256*w = R/256 := by field_simp; ring
  have hv : testing (48*(R/w/256*w)) x ⊆ testing (R/4) x := by
    intro t h
    change dist t x ≤ 48*(R/w/256*w) at h
    rw [hr] at h
    change dist t x ≤ R/4
    linarith only [h,hz,dist_nonneg (x := x) (y := z)]
  have heq (ξ : Space Ω) : ham (d.changed.medium hG ξ ha ht) = d.changed.b.A ξ := d.changed.principal_eq hG ha ξ
  have hh : FormError (ham p) (ham q) (w^2) ε (testing (48*(R/w/256*w)) x) := by
    rw [heq ω,heq ν]
    exact fun f h => (changed_forms d hf) f (h.mono fun _ h' h₀ => h' (fun h₁ => h₀ (hv h₁)))
  have ht' := close_response hw hu (half_pos hd) hκ hγ he p q (hl hw hu hπ hG y d ω ha ht hp)
    (hl hw hu hπ hG y d ν ha ht hq) hh (hc hw hu hπ hG y d ha ht) (hz.trans_eq hr.symm)
  rw [mixedRead,mixedRead,← d.changed_G,← d.changed_G,← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg y.positive.le _),
    show y.S^3 = w^6 by rw [ht]; ring, show min κ γ/256*(R/w) = min κ γ*(R/w/256) by ring]
  exact ht'

theorem mixed_local_samples (hd : 0 < β) (hH : 0 < H) (h : 0 < c) :
    ∃ D b : ℝ, 0 < D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact (Space Ω) β) (d : Reference y), y.a = matrixHeat G hG → y.S = w^2 →
      ∀ ω ν : Space Ω, Prepared (y.b.V ω) w heatCost → Prepared (y.b.V ν) w heatCost →
      ∀ {x z : UnitTorus} {R : ℝ}, 0 ≤ R →
      FormError (y.b.A ω) (y.b.A ν) (w^2) (H*Real.exp (-(c*(R/w)))) (testing (R/4) x) →
      ‖mixedRead d ω (x,z) -
        mixedRead d ν (x,z)‖ ≤ D*Real.exp (-(b*(R/w))) := by
  obtain ⟨C,M,b,hC,hM,hb,hn⟩ := mixed_near_samples (Ω := Ω) hd (show 0 ≤ heatCost by unfold heatCost; positivity)
  obtain ⟨A,a,hA,ha,hf⟩ := mixed_decay (Ω := Ω) hd
  let s := min (min b c) (a/256)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨C+M*H+(2*A+1),s,by positivity,hs,?_⟩
  intro w hw hu hπ G hG y d hy ht ω ν hp hq x z R hr he
  have hh : 0 ≤ R/w := by positivity
  by_cases hx : dist x z ≤ R/256
  · have hv := hn hw hu hπ hG y d hy ht ω ν hp hq hx (by positivity) he
    have hu' {r : ℝ} (hle : s ≤ r) : Real.exp (-(r*(R/w))) ≤ Real.exp (-(s*(R/w))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle hh))
    refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le))
    rw [add_mul,← mul_assoc M]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu' ((min_le_left _ _).trans
      (min_le_left _ _))) hC) (mul_le_mul_of_nonneg_left (hu' ((min_le_left _ _).trans
      (min_le_right _ _))) (by positivity))
  · have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (not_le.mp hx).le hw.le) ha.le
    have h₂ := mul_le_mul_of_nonneg_right (show s ≤ a/256 from min_le_right _ _) hh
    rw [show a * (R/256/w) = a/256 * (R/w) by ring] at h₁
    have h₃ : Real.exp (-a*(dist x z/w)) ≤ Real.exp (-(s*(R/w))) :=
      Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (h₂.trans h₁))
    have hv (t : Space Ω) (h' : Prepared (y.b.V t) w heatCost) :
        ‖mixedRead d t (x,z)‖ ≤ A*Real.exp (-(s*(R/w))) := by
      exact (hf hw hu hπ hG y t d hy ht h' (x,z)).trans (mul_le_mul_of_nonneg_left h₃ hA)
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (hv ω hp) (hv ν hq)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hC,mul_nonneg hM hH.le]) (Real.exp_pos _).le
end Comparison
end Critical.Shield.Reset
