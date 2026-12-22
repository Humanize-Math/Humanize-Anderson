import PaperAlignment.PrefixChargeArc
import PaperAlignment.PrefixChargeSpread

/-! Initial variance of the actual screened field, uniformly including
the early observations where a retained radius does not exist. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperInitialVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {i j : ℕ} {u x y g A D : ℝ}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

theorem start_charge_error (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W φ q m L B J b.p →
      b.p.i.length = N → let g := coupling b.p.i.strength b.p.i.ε
      |prefixVariance P b.p 0 (b.p.r.logPoint 0) - g^2| ≤ C * (g^2*Real.sqrt g) := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨A,η,hA,hη,hgauss⟩ := raw_pair_spread φ hα (ratioBound (L+1) B) (Real.sqrt_nonneg _)
  obtain ⟨C,γ,hC,hγ,hspread⟩ := scan_spread W φ m (L+1) B hm
  obtain ⟨R,hR,her⟩ := start_error φ m J hα hb
  have hη' : 0 < min γ η/769 := by positivity
  obtain ⟨D,hD⟩ := spatial_cost (by positivity : 0 < min γ η/769/64/16)
  have := hD.bound
  refine ⟨(R+C+A)*(1+D)^7,by positivity,?_⟩
  filter_upwards [hspread,Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*Real.pi)] with N hs hg h₁ h₂
  intro s b ha he g
  subst N
  let i := b.p.i
  obtain ⟨c,hc,hm⟩ := ha.born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*(φ.radius+3) ≤ i.length at h₁
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start b) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    change 2*Real.pi ≤ i.length at h₂
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start b))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hgu := (hg _ ha.corridor).2.1
  have hgp : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  let t := start b
  let ht' := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start b)))
  let F := tensor (I:=Fin 2) μ₀ ((full b).field 0 t) t
  let G := rawPair (Seed.copy W 0) φ i ht'
  have hu : 1/16*Real.exp (start b)^2 ≤ 1 := by linarith only [ht]
  have hd : ∀ z, ‖F z-G z‖ ≤ R*g^3/Real.exp t^(6*2:ℕ) := by
    intro z
    unfold F t
    rw [start_tensor]
    exact her W b hc hclear hπ ht hgu hm z
  have he' := difference_spread hgp hgu hC hA hR hγ hη
    (hs ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
    (hgauss (Seed.copy W 0) i (Real.exp_pos (start b)) (start_ratio W φ hc) hu) hd
  have hb' := he'.integrate hη' (by positivity) (by decide) (by decide) hD
  rw [show (2*2:ℕ) = 4 from rfl,mul_div_cancel_right₀ _ (by positivity),
    mul_right_comm (R+C+A)] at hb'
  have h₀ : b.p.r.logPoint 0 = t := by rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]; rfl
  have hI := (full b).mean_inputs ha.origin (Nat.zero_le _) (start_region b)
  have hF : (∫ z, F z) = (prefixVariance P b.p 0 (b.p.r.logPoint 0) : ℂ) := by
    rw [prefixVariance,h₀,track_field (full b) ha.origin (Nat.zero_le _) (start_region b)]
    exact PairHeat.pair_mass μ₀ hI
  obtain ⟨hGi,hG⟩ := raw_pair_mass (Seed.copy W 0) φ i hα (Real.exp_pos (start b)) hu
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hFi : Integrable F :=
    (PairHeat.pair_cont μ₀ (PairHeat.limited hI) t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_pow,
    ← hF,← hG,← integral_sub hFi hGi]
  exact (norm_integral_le_integral_norm _).trans hb'

end Critical.Shield.Method
