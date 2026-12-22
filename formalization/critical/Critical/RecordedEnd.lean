import Critical.RecordedShort
import Critical.ScreenTail
import Critical.ScreenSum
import Critical.Meter

/-!
# The positive real inverse at the screening radius in §13

The final masked operator receives the physical Fourier correction L.
At each previous counting time positivity preserves the old lower bound.
The kinetic estimate absorbs L for one more unit of the microscopic
constant. Thus the corrected sample has its own spectral count, and its
real inverse is evaluated at zero damping on the same Gaussian sample.
-/
noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace PositiveEnd
open RealAxis.HeatSymbol
variable {Z : Type*} [MeasurableSpace Z]

def corrected (d : Modes.Sample Z) (a : RealAxis.HeatSymbol) (s : ℝ) : Modes.Sample Z where
  ref := d.ref
  V z := d.V z + a.L s
  meas u := (d.meas u).add_const (a.L s u)
  symm z x y := by
    have hs : (a.L s).toLinearMap.IsSymmetric :=
      (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
        (fun u => Complex.conj_eq_iff_im.mpr (reference_real a s u))
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      inner_add_left,inner_add_right,d.symm]
    exact congrArg (_ + ·) (hs x y)

theorem corrected_apply (d : Modes.Sample Z) (a : RealAxis.HeatSymbol)
    (s : ℝ) (z : Z) (u : UnitTorusDomain) :
    (corrected d a s).A z u = d.A z u + a.L s (u:UnitTorusL2) := by
  rw [Modes.Sample.apply,Modes.Sample.apply,add_assoc]
  rfl

private theorem corr_eq (a : RealAxis.HeatSymbol) (s : ℝ) :
    Screen.corr a (time s) = a.L s := by
  rw [time,Screen.corr_radius a (Real.exp_pos _),Real.log_exp,neg_neg]

private theorem Lpos (a : RealAxis.HeatSymbol) (s : ℝ) (u : UnitTorusL2) :
    0 ≤ (⟪u,a.L s u⟫_ℂ).re := by
  rw [← inner_conj_symm u (a.L s u),Complex.conj_re,← corr_eq]
  exact Screen.corr_pos a (time_pos _) u

private theorem Lnorm (a : RealAxis.HeatSymbol) (s : ℝ) :
    ‖a.L s‖ ≤ (time s)⁻¹ := by
  unfold RealAxis.HeatSymbol.L
  exact torusFourierMultiplier_norm_le _ _ _

variable {d : Modes.Sample Z} {z : Z} {D δ B s : ℝ}
    (h : Modes.Sample.Ending d z D δ B)

private theorem time_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h.last) :
    h.t i ≤ h.t j := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (h.evolution.times j hj).1

theorem gap (hl : h.t h.last ≤ time s) (hu : time s ≤ (1+10*δ/2)*h.t h.last)
    (i : ℕ) : 10*δ/time s ≤ (corrected d h.a s).energy z i := by
  let e := corrected d h.a s
  let u : UnitTorusDomain := ⟨e.basis z i,e.mem z i⟩
  have hg := h.evolution.at_radius le_rfl hl hu u
  rw [h.endpoint,Screen.level,corr_eq] at hg
  have he : (⟪e.A z u,(u:UnitTorusL2)⟫_ℂ).re = e.energy z i := by
    rw [show e.A z u = _ from e.eig z i,inner_smul_left,Complex.conj_ofReal]
    change (↑(e.energy z i) * ⟪e.basis z i,e.basis z i⟫_ℂ).re = _
    simp only [inner_self_eq_norm_sq_to_K,(e.basis z).orthonormal.norm_eq_one,
      RCLike.ofReal_one,one_pow,mul_one,Complex.ofReal_re]
  change 10*δ/time s ≤ e.energy z i
  rw [← he,show e.A z u = _ from corrected_apply _ _ _ _ _,inner_add_left,Complex.add_re]
  have hm : Screen.mass u = 1 := by
    change ‖e.basis z i‖^2 = 1
    rw [(e.basis z).orthonormal.norm_eq_one,one_pow]
  rw [hm,mul_one] at hg
  exact hg

theorem kinetic (hl : h.t h.last ≤ time s) (i : ℕ) :
    ‖torusFreeGenerator 1 ⟨(corrected d h.a s).basis z i,(corrected d h.a s).mem z i⟩‖ ≤
      4 * (|(corrected d h.a s).energy z i| + (B+1)/(h.t 0/2)) := by
  let e := corrected d h.a s
  let u : UnitTorusDomain := ⟨e.basis z i,e.mem z i⟩
  have h₀ : 0 < h.t 0 := h.evolution.ht 0
  have hp := h.potential
  have hL : ‖h.a.L s‖ ≤ (h.t 0)⁻¹ := by
    refine (Lnorm _ _).trans ?_
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le h₀ ((time_mono h (Nat.zero_le _) le_rfl).trans hl)
  have hV : ‖e.V z‖ ≤ (B+1)/(h.t 0/2) := by
    refine (norm_add_le (d.V z) (h.a.L s)).trans ?_
    rw [show (B+1)/(h.t 0/2) = 2*(B/h.t 0+(h.t 0)⁻¹) by ring]
    linarith only [hp,hL,norm_nonneg (d.V z),norm_nonneg (h.a.L s)]
  have he : ‖e.A z u‖ = |e.energy z i| := by
    rw [show e.A z u = _ from e.eig z i,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      (e.basis z).orthonormal.norm_eq_one,mul_one]
  have hv := (e.V z).le_opNorm (u:UnitTorusL2)
  rw [show ‖(u:UnitTorusL2)‖ = 1 from (e.basis z).orthonormal.norm_eq_one i,mul_one] at hv
  have hr := e.ref.near u
  have hb : ‖torusFreeGenerator 1 u‖ ≤ ‖e.A z u‖ + ‖e.A z u - torusFreeGenerator 1 u‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (e.A z u) (e.A z u - torusFreeGenerator 1 u)
  rw [e.apply,add_sub_right_comm] at hb
  rw [e.apply] at he
  change ‖torusFreeGenerator 1 u‖ ≤ 4 * (|e.energy z i| + (B+1)/(h.t 0/2))
  linarith only [hb,he,hv,hV,hr,norm_nonneg (torusFreeGenerator 1 u),
    norm_add_le (e.ref.D u - torusFreeGenerator 1 u) (e.V z u)]

/-- Use the earlier screening times at half their value for the isotropic
count. No a priori count on the new eigenbasis is required. -/
def countData (hl : h.t h.last ≤ time s) :
    GapCount.Data ((corrected d h.a s).basis z) ((corrected d h.a s).energy z)
      D δ (B+1) ScreenCount.traceConstant where
  last := h.last
  t i := h.t i/2
  L i := freeCorrection 1 (h.t i/2) zero_lt_one (half_pos (h.evolution.ht i))
  positive i := half_pos (h.evolution.ht i)
  step i hi := by
    have ht := (h.evolution.times i hi).2
    linarith only [ht,mul_le_mul_of_nonneg_right h.evolution.small (h.evolution.ht i).le,
      h.evolution.ht i]
  final := by rw [show 2*(h.t h.last/2) = h.t h.last by ring]; exact h.final
  mem := (corrected d h.a s).mem z
  kinetic := kinetic h hl
  gap i hi := by
    refine GapCount.gap_of_form ((corrected d h.a s).mem z) ((corrected d h.a s).eig z) ?_
    intro u
    have h₀ := half_pos (h.evolution.ht i)
    have hg := h.lower h₀ (by linarith only [time_mono h (Nat.zero_le i) hi])
      (by linarith only [time_mono h hi le_rfl]) u
    rw [ScreenCount.energy_eq] at hg
    rw [corrected_apply,inner_add_right,Complex.add_re]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show δ ≤ 5*δ by linarith only [h.pos]) h₀.le) (Screen.mass_nn _)).trans
      (hg.trans (add_le_add (le_add_of_nonneg_right (Lpos _ _ _)) le_rfl))
  trace i hi := GapCount.exists_trace.choose_spec.2 (half_pos (h.evolution.ht i))
    (by linarith only [time_mono h hi le_rfl,h.endtime]) _

variable {σ g N : ℝ}

/-- Evaluation at zero damping is a genuine two-sided inverse on every
sample with positive spectrum. -/
theorem real (hg : 0 < g) (he : ∀ i, g ≤ d.energy z i) :
    IsDomainInverse (d.A z) (d.atDamping 0 z) := by
  have hr := d.resolver.complex_spec z (Complex.I*((0:ℝ):ℂ)) (d.basis z) (d.energy z)
    (d.mem z) (d.eig z) (fun j => by
      rw [Complex.ofReal_zero,mul_zero,sub_zero]
      exact Complex.ofReal_ne_zero.mpr (hg.trans_le (he j)).ne')
  rw [Complex.ofReal_zero,mul_zero,zero_smul,sub_zero] at hr
  simpa only [Modes.Sample.atDamping,Modes.Resolver.damped,Complex.ofReal_zero,mul_zero] using hr

theorem real_diag (hg : 0 < g) (he : ∀ i, g ≤ d.energy z i) (i : ℕ) :
    d.atDamping 0 z (d.basis z i) = (d.energy z i:ℂ)⁻¹ • d.basis z i := by
  have hh := (real hg he).inverse_apply ⟨d.basis z i,d.mem z i⟩
  rw [d.eig,map_smul] at hh
  exact (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr (hg.trans_le (he i)).ne')).mpr hh

private theorem complex_lower (hg : 0 < g) (he : ∀ i, g ≤ d.energy z i)
    (σ : ℝ) (i : ℕ) : g ≤ ‖(d.energy z i:ℂ) - Complex.I*(σ:ℂ)‖ := by
  refine (he i).trans ?_
  simpa [abs_of_pos (hg.trans_le (he i))] using
    Complex.abs_re_le_norm ((d.energy z i:ℂ) - Complex.I*(σ:ℂ))

theorem damped_diag (hg : 0 < g) (he : ∀ i, g ≤ d.energy z i) (hσ : 0 < σ) (i : ℕ) :
    d.atDamping σ z (d.basis z i) =
      ((d.energy z i:ℂ) - Complex.I*(σ:ℂ))⁻¹ • d.basis z i := by
  have hh := (d.atDamping_spec σ hσ z).inverse_apply ⟨d.basis z i,d.mem z i⟩
  change d.atDamping σ z (d.A z ⟨d.basis z i,d.mem z i⟩ -
    (Complex.I*(σ:ℂ)) • d.basis z i) = d.basis z i at hh
  rw [d.eig,← sub_smul,map_smul] at hh
  exact (eq_inv_smul_iff₀ (norm_pos_iff.mp
    (hg.trans_le (complex_lower hg he σ i)))).mpr hh

theorem damped_norm (hg : 0 < g) (he : ∀ i, g ≤ d.energy z i) (hσ : 0 < σ) :
    ‖d.atDamping σ z‖ ≤ g⁻¹ := by
  refine SpectralModel.norm_of_diagonal (d.basis z) _ _ (inv_nonneg.mpr hg.le)
    (damped_diag hg he hσ) (fun i => ?_)
  rw [norm_inv,← one_div,← one_div]
  exact one_div_le_one_div_of_le hg (complex_lower hg he σ i)

def countConstant (δ B : ℝ) := GapCount.constant δ (B+1) ScreenCount.traceConstant

theorem countConstant_nonneg (δ B : ℝ) : 0 ≤ countConstant δ B :=
  le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 160000) (sq_nonneg _)) (le_max_left _ _)

def traceBound (D δ B s N : ℝ) :=
  countConstant δ B*D^2*((10*δ/time s)^2)⁻¹ + 8*countConstant δ B*Real.exp 2*(N+1)

def cost (D δ B s N σ : ℝ) :=
  σ⁻¹ * (8*ScreenCount.traceConstant*Real.exp (6*s)) * (10*δ/time s)⁻¹ +
    σ * traceBound D δ B s N

theorem cost_nonneg (D B s : ℝ) (hd : 0 < δ) (hN : 1 ≤ N) (hσ : 0 < σ) :
    0 ≤ cost D δ B s N σ := by
  have ht := time_pos s
  have hc := countConstant_nonneg δ B
  have hC := ScreenCount.traceConstant_nonneg
  have hn := zero_le_one.trans hN
  unfold cost traceBound
  positivity

theorem screen (hl : h.t h.last ≤ time s) (hu : time s ≤ (1+10*δ/2)*h.t h.last)
    (hs : 0 ≤ s) (hσ : 0 < σ) (hD : 1 ≤ D) (hN : 1 ≤ N) (hB : 0 ≤ B) :
    Nonempty (ScreenEnd (d.atDamping σ z) ((corrected d h.a s).atDamping 0 z)
      (cost D δ B s N σ) (σ/Real.exp (6*N)^2)) := by
  let e := corrected d h.a s
  have hg : 0 < 10*δ/time s := div_pos h.evolution.hd (time_pos _)
  have he : ∀ i, 10*δ/time s ≤ e.energy z i := gap h hl hu
  obtain ⟨J,hJ,hj⟩ := screenSum hD hN (countConstant_nonneg δ B) hg he
    ((countData h hl).count hD h.pos (by linarith only [hB]) ScreenCount.traceConstant_nonneg)
  have ht : Damping (e.atDamping 0 z) (e.atDamping σ z)
      (σ * traceBound D δ B s N) (σ/Real.exp (6*N)^2) :=
    ⟨e.basis z,e.energy z,J,σ,Real.exp (6*N),hσ.le,fun i => (hg.trans_le (he i)).ne',
      real_diag hg he,damped_diag hg he hσ,Real.exp_pos _,hJ,le_rfl,
      mul_le_mul_of_nonneg_left hj hσ.le⟩
  refine ⟨⟨_,_,h.a.L s,_,_,_,?_,d.atDamping_spec σ hσ z,e.atDamping_spec σ hσ z,
    h.a.nuclearTail_of_nonneg hs,ht,?_⟩⟩
  · intro f
    simp only [RealAxis.damp,LinearMap.sub_apply,LinearMap.smul_apply,e,corrected_apply]
    abel
  · have hF : 0 ≤ 8*ScreenCount.traceConstant*Real.exp (6*s) :=
      mul_nonneg (mul_nonneg (by norm_num) ScreenCount.traceConstant_nonneg) (Real.exp_pos _).le
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (d.atDamping_norm σ hσ z) hF)
      (damped_norm hg he hσ) (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hσ.le) hF)) le_rfl

end PositiveEnd

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N B ξ a : ℝ} (b : Record.Band φ W N B ξ a) (p : Translates) (d : ℝ)

namespace PositiveEnd

/-- The squared radius is exp(-βN)², up to the last partial step. -/
def Evolution : Prop :=
  ∀ ω, ∃ h : Run b.layers.layer ω b.layers.k b.layers.D b.layers.δ b.layers.B,
    h.a = reference b.p ∧
    h.t b.layers.k ≤ RealAxis.HeatSymbol.time (b.β*N) ∧
    RealAxis.HeatSymbol.time (b.β*N) ≤ (1+10*b.layers.δ/2)*h.t b.layers.k

def sample := corrected (b.atLayer b.layers.k) (reference b.p) (b.β*N)
def inverse := (sample b).atDamping 0
def sigma := Real.exp (-20*b.β*N)
def allowance := cost b.layers.D b.layers.δ b.layers.B (b.β*N) N (sigma b)

theorem measurable : Measurable (inverse b) := (sample b).atDamping_measurable 0

theorem inverse_spec (h : Evolution b) (ω : Ω × ℝ) :
    IsDomainInverse ((reference b.p).screened (b.β*N) ((b.atLayer b.layers.k).A ω))
      (inverse b ω) := by
  have ha : (reference b.p).screened (b.β*N) ((b.atLayer b.layers.k).A ω) =
      (sample b).A ω := by
    ext u : 1
    exact (corrected_apply _ _ _ _ _).symm
  rw [ha]
  obtain ⟨q,hq,hl,hu⟩ := h ω
  refine real (g := 10*b.layers.δ/RealAxis.HeatSymbol.time (b.β*N))
    (div_pos q.positive (RealAxis.HeatSymbol.time_pos _)) ?_
  unfold sample
  rw [← hq]
  exact gap q.ending hl hu

theorem screen_end (h : Evolution b) (ω : Ω × ℝ) :
    Nonempty (ScreenEnd (b.layers.start (sigma b) b.layers.k ω) (inverse b ω)
      (allowance b) (sigma b/Real.exp (6*N)^2)) := by
  obtain ⟨q,hq,hl,hu⟩ := h ω
  unfold inverse sample
  rw [← hq]
  exact screen q.ending hl hu (mul_nonneg b.hβ.le (zero_le_one.trans b.param.hn))
    (Real.exp_pos _) b.layers.hD b.param.hn b.layers.aux.2

theorem allowance_nonneg : 0 ≤ allowance b :=
  cost_nonneg _ _ _ b.layers.aux.1 b.param.hn (Real.exp_pos _)

end PositiveEnd

open PositiveEnd

/-- Both real endpoints are fixed. The remaining analytic inputs describe
the insertion charges, stationarity, the modification and the contractions
of the centered scalar observable. -/
structure ScreenedObservation where
  Y : Ω × ℝ → ℝ
  shift : ℝ
  H : ℝ
  run : b.layers.Prefix (sigma b) b.layers.k H
  evolution : PositiveEnd.Evolution b
  stationary : ∀ L ∈ ({b.R,PositiveEnd.inverse b} : Set (Ω × ℝ → UnitTorusOperator)), ∀ z,
    (normalProduct P : Measure (Ω × ℝ)).map (fun ω => p.eval (L ω) z) =
    (normalProduct P : Measure (Ω × ℝ)).map (fun ω => p.eval (L ω) 0)
  changed : Set (Ω × ℝ)
  changed_meas : MeasurableSet changed
  unchanged : ∀ ω ∉ changed, p.eval (PositiveEnd.inverse b ω) 0 - shift = Y ω
  budget : 4*|N⁻¹|^3 / p.w^2 *
    ((sigma b / Real.exp (6*N)^2 + sigma b / Real.exp (6*N)^2)*p.C +
      (sigma b * (4 * Real.exp (2*ξ*N)) * (b.C * Real.exp (4*b.β*N)) + H +
        allowance b)*(p.B*p.w^4)) +
    B*Real.exp (-a*N) * 2 + (normalProduct P : Measure (Ω × ℝ)).real changed * 2 ≤
      d/12*(N⁻¹)^11
  measurable : Measurable Y
  terms : Third.Contractions (normalProduct P : Measure (Ω × ℝ)) Y N⁻¹ d
  moment : Integrable (fun x => |Y x|^5) (normalProduct P : Measure (Ω × ℝ))
  centered : (∫ x, Y x ∂(normalProduct P : Measure (Ω × ℝ))) = 0
  fifth : 400*(N⁻¹)^4*(1+∫ x, |Y x|^5 ∂(normalProduct P : Measure (Ω × ℝ)))^2 ≤ d

variable {b p d}
def ScreenedObservation.recorded (h : ScreenedObservation b p d) (hf : Continuous p.f) :
    RecordedObservation b p d where
  R := PositiveEnd.inverse b
  Y := h.Y
  shift := h.shift
  H := h.H
  C := allowance b
  δ := sigma b / Real.exp (6*N)^2
  pos := ⟨allowance_nonneg b,div_nonneg (Real.exp_pos _).le (sq_nonneg _)⟩
  run := h.run
  screen ω _ := screen_end b h.evolution ω
  right_meas := p.measurable_eval hf (PositiveEnd.measurable b)
  stationary := h.stationary
  changed := h.changed
  changed_meas := h.changed_meas
  unchanged := h.unchanged
  budget := h.budget
  measurable := h.measurable
  terms := h.terms
  moment := h.moment
  centered := h.centered
  fifth := h.fifth

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

def ScreenedExperiments (c : ℝ) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) : Prop :=
  ∀ (i : ℕ → Cutoff) (x : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto x atTop (𝓝 m) →
    ∃ r C d : ℝ, 0 < r ∧ 18*r < c/2 ∧ 0 < d ∧ ∀ᶠ j in atTop,
      ∃ f : Family K (Real.exp (-r*scale j)) C,
        ∀ᶠ n in atTop, ∃ (p : K) (B ξ a : ℝ) (b : Record.Band φ W (scale j) B ξ a),
          b.p.law φ W = e (S.coarse j (S.data (i n) (x n) j)) ∧
          Nonempty (ScreenedObservation b (f.translates p) d)

variable {e S} {c : ℝ}
theorem ScreenedExperiments.recorded (h : ScreenedExperiments e S c φ W) :
    RecordedExperiments e S c φ W := by
  intro i x m hi hx
  obtain ⟨r,C,d,hr,hs,hd,hj⟩ := h i x m hi hx
  refine ⟨r,C,d,hr,hs,hd,?_⟩
  filter_upwards [hj] with j h₁
  obtain ⟨f,hf⟩ := h₁
  refine ⟨f,?_⟩
  filter_upwards [hf] with n hn
  obtain ⟨p,B,ξ,a,b,hl,⟨q⟩⟩ := hn
  exact ⟨p,B,ξ,a,b,hl,⟨q.recorded (continuous_unitTorusTranslation (f.f p))⟩⟩

end Critical.ShortTest
