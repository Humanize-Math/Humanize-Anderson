import Critical.AnnulusPowerSolved

/-! Any integer power, with a Fatou passage to the domain representative. -/
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance allPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}
namespace Powers

def massP (p : ℕ) (f : Field) := ∫ x, ‖f x‖^p ∂ν
def surf (p : ℕ) (f : Field) := (eLpNorm f (p:ℝ≥0∞) ν).toReal

theorem surf_nn (p : ℕ) (f : Field) : 0 ≤ surf p f := ENNReal.toReal_nonneg

theorem memP (p : ℕ) (f : Field) : MemLp f (p:ℝ≥0∞) ν :=
  f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem surf_pow {p : ℕ} (hp : p ≠ 0) (f : Field) : surf p f ^ p = massP p f := by
  have hx := (memP p f).eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp) (by simp)
  have he := congrArg (fun c : ℝ≥0∞ => c.toReal^p) hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at he
  have ha : 0 ≤ ∫ z, ‖f z‖^p ∂ν := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul_natCast ha,
    inv_mul_cancel₀ (by exact_mod_cast hp : (p:ℝ) ≠ 0),Real.rpow_one] at he
  exact he

theorem surf_add {p : ℕ} (hp : 1 ≤ p) (f g : Field) :
    surf p (f+g) ≤ surf p f + surf p g := by
  have ha := eLpNorm_add_le f.continuous.aestronglyMeasurable g.continuous.aestronglyMeasurable
    (μ := ν) (by exact_mod_cast hp : (1:ℝ≥0∞) ≤ (p:ℝ≥0∞))
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(memP p f).eLpNorm_ne_top,(memP p g).eLpNorm_ne_top⟩) ha
  rw [ENNReal.toReal_add (memP p f).eLpNorm_ne_top (memP p g).eLpNorm_ne_top] at hh
  exact hh

theorem massP_bound {f : Field} {v : UV} {p : ℕ} {a L : ℝ}
    (hv : (fun x => f x) =ᵐ[ν] v) (ha : 0 ≤ a)
    (hu : ∀ᵐ x ∂ν, ‖f x‖ ≤ L) (hl : ‖v‖ ≤ a*L) :
    massP (p+2) f ≤ L^(p+2) * a^2 := by
  have hn : 0 ≤ L := (norm_nonneg _).trans hu.exists.choose_spec
  have hi := (square_integrable v).const_mul (L^p)
  refine (integral_mono_ae (ci (by fun_prop)) hi ?_).trans ?_
  · filter_upwards [hu,hv] with x hx h
    change f x = v x at h
    rw [pow_add,← h]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx p) (sq_nonneg _)
  rw [integral_const_mul,complexL2_integral_norm_sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl 2)
    (pow_nonneg hn p)).trans_eq (by rw [pow_add]; ring)

theorem mass_limit (r : ℕ) {U : ℕ → Field} (h : Tendsto (fun n => l2 (U n)) atTop (𝓝 u))
    {D : ℝ} (hD : 0 ≤ D) (hh : ∀ n, massP r (U n) ≤ D) :
    Integrable (fun x => ‖u x‖^r) ν ∧ (∫ x, ‖u x‖^r) ≤ D := by
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  let b := fun n x => ENNReal.ofReal (‖U (p n) x‖^r)
  have he : (∫⁻ x, ENNReal.ofReal (‖u x‖^r) ∂ν) ≤ ENNReal.ofReal D := by
    have hs : ∀ n, Measurable (b n) := by intro n;unfold b;fun_prop
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le hs).trans ?_)
    · filter_upwards [hp,ae_all_iff.mpr (fun n => l2_ae (U (p n)))] with x he hf
      have ha : Tendsto (fun n => U (p n) x) atTop (𝓝 (u x)) := by
        exact he.congr' (Eventually.of_forall hf)
      exact (ENNReal.tendsto_ofReal (ha.norm.pow r)).liminf_eq.ge
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_))
    intro n
    unfold b
    rw [← ofReal_integral_eq_lintegral_ofReal (ci (by fun_prop))
      (Eventually.of_forall fun _ => by simp)]
    exact ENNReal.ofReal_le_ofReal (hh (p n))
  have hn : (0 : UnitTorus → ℝ) ≤ᵐ[ν] (fun x => ‖u x‖^r) :=
    Eventually.of_forall fun _ => by simp
  have hi : Integrable (fun x => ‖u x‖^r) ν :=
    ⟨((Lp.stronglyMeasurable u).norm.pow r).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hD).mp he⟩

end Powers
end Critical.Shield.Spatial.Quartic
