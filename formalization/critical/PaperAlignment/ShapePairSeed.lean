import Critical.RadialSeed
import PaperAlignment.ShapePairScan
import PaperAlignment.ShapeCellSeed
import PaperAlignment.ShapeSeedPair

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segRadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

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

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))


theorem segment_uniform_start_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ J : ℝ, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J b.p →
      b.p.i.length = N → Spread γ (Real.exp (start b)) (C*(coupling b.p.i.strength b.p.i.ε)^2)
        (tensor (I := Fin 2) μ₀ ((full b).field 0 (start b)) (start b)) := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨A,η,hA,hη,hgauss⟩ := segment_raw_pair_spread φ χ hα (ratioBound (L+1) B) (Real.sqrt_nonneg _)
  obtain ⟨C,γ,hC,hγ,hspread⟩ := segment_scan_spread W φ χ m (L+1) B hm
  refine ⟨1+C+A+A,min γ η/769,by positivity,by positivity,?_⟩
  intro J
  obtain ⟨R,hR,her⟩ := segment_start_error φ χ m J hα hb
  filter_upwards [coupling_margin R hR,hspread,Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius+3)),eventually_ge_atTop (2*Real.pi)] with N hR' hs hg h₁ h₂
  intro t₀ ht₀ s b ha he
  subst N
  let i := b.p.i
  obtain ⟨c,hc,hm⟩ := ha.born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*((segment φ χ t₀ ht₀).radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*((segment φ χ t₀ ht₀).radius+3) ≤ i.length at h₁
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
  refine uniform_spread hgp hgu hC hA hR (hR' _ ha.corridor) hγ hη
    (hs ht₀ ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
    (hgauss ht₀ (Seed.copy W 0) i (Real.exp_pos (start b)) (start_ratio W (segment φ χ t₀ ht₀) hc) (by linarith only [ht])) ?_
  intro z
  rw [start_tensor]
  exact her ht₀ W b hc hclear hπ ht hgu hm z

theorem segment_uniform_start_pair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : ℝ, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J b.p →
      b.p.i.length = N → loadAt μ₀ ((full b).field 0 (start b)) 2 (start b) ≤
        C * (coupling b.p.i.strength b.p.i.ε)^2 := by
  obtain ⟨C,γ,hC,hγ,h⟩ := segment_uniform_start_spread W φ χ m L hm hb
  obtain ⟨A,hA⟩ := spatial_cost (by positivity : 0 < γ/64/16)
  have := hA.bound
  refine ⟨C*(1+A)^7,by positivity,?_⟩
  intro J
  filter_upwards [h J] with N hn
  intro t₀ ht₀ s b ha he
  have ht := (hn ht₀ ha he).integrate hγ (by positivity) (by decide) (by decide) hA
  rw [show (2*2:ℕ) = 4 from rfl,mul_div_cancel_right₀ _ (by positivity),mul_right_comm C] at ht
  exact ht

theorem segment_start_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J b.p →
      b.p.i.length = N → Spread γ (Real.exp (start b)) (C*(coupling b.p.i.strength b.p.i.ε)^2)
        (tensor (I := Fin 2) μ₀ ((full b).field 0 (start b)) (start b)) := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨A,η,hA,hη,hgauss⟩ := segment_raw_pair_spread φ χ hα (ratioBound (L+1) B) (Real.sqrt_nonneg _)
  obtain ⟨C,γ,hC,hγ,hspread⟩ := segment_scan_spread W φ χ m (L+1) B hm
  obtain ⟨R,hR,her⟩ := segment_start_error φ χ m J hα hb
  refine ⟨R+C+A+A,min γ η/769,by positivity,by positivity,?_⟩
  filter_upwards [hspread,Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius+3)),eventually_ge_atTop (2*Real.pi)] with N hs hg h₁ h₂
  intro t₀ ht₀ s b ha he
  subst N
  let i := b.p.i
  obtain ⟨c,hc,hm⟩ := ha.born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*((segment φ χ t₀ ht₀).radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*((segment φ χ t₀ ht₀).radius+3) ≤ i.length at h₁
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
  refine error_spread hgp hgu hC hA hR hγ hη
    (hs ht₀ ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
    (hgauss ht₀ (Seed.copy W 0) i (Real.exp_pos (start b)) (start_ratio W (segment φ χ t₀ ht₀) hc) (by linarith only [ht])) ?_
  intro z
  rw [start_tensor]
  exact her ht₀ W b hc hclear hπ ht hgu hm z

end Critical.Shield.Method
