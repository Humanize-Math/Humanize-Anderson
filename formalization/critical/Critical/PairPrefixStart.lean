import Critical.PairPrefixLocal

/-! Initial covariance localised on the actual physical tape, including
the clipping and the quadratic part of the screened inverse. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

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

theorem start_tensor (b : Visit (law P : Measure (Space Ω)) scope) (z : Ends (Fin 2)) :
    let ht := mul_pos (show (0:ℝ) < 1/16 by norm_num) (sq_pos_of_pos (Real.exp_pos (start b)))
    tensor μ₀ ((full b).field 0 (start b)) (start b) z =
      uvOrderedCumulant (supply P) (fun j => startEntry ht b (z (j,false),z (j,true))) := by
  intro ht
  have hid {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s) (U : UnitTorusOperator) (z) :
      physicalHeatSmoothedKernel ht U z = physicalHeatSmoothedKernel hs U z := by subst s; rfl
  unfold tensor physicalHeatCumulant startEntry
  simp_rw [hid (peeling (start b)) ht (by unfold radiusTime; ring)]
  rfl

theorem scan_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.Origin W φ L B → b.p.i.length = N →
      ∀ (r : Track b) (j : ℕ), j ≤ r.k →
      ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Spread γ (Real.exp x) C (tensor (I := Fin 2) μ₀ (r.field j x) x) := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := tape_sources (L := L) (B := B) W φ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  let A := max (32*Real.pi) (2*m.separation φ L B)
  refine ⟨tally A H γ 2,pace γ,tally_nonneg hH _ _ _,pace_pos hγ,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hlen
  intro s b ho he r j hj x hx
  subst N
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt b.inside
  have hp := (pad_tape ho hj' h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    have hu := h₂.trans (b.p.r.unit _ hj')
    unfold radiusTime
    linarith only [hu]
  exact spread_tape (hs ho hlen r j hj x hx (peeling x) h₀.le h₀.ge ht)
    (field_real r ho hj hx) hj' (le_max_left _ _) hp hH hγ (by decide)

theorem start_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hm : m.Profiles) (hb : 0 < B) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, AdmissibleRecord W φ q m L B J b.p →
      b.p.i.length = N → Spread γ (Real.exp (start b)) (C*(coupling b.p.i.strength b.p.i.ε)^2)
        (tensor (I := Fin 2) μ₀ ((full b).field 0 (start b)) (start b)) := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨A,η,hA,hη,hgauss⟩ := raw_pair_spread φ hα (ratioBound (L+1) B) (Real.sqrt_nonneg _)
  obtain ⟨C,γ,hC,hγ,hspread⟩ := scan_spread W φ m (L+1) B hm
  obtain ⟨R,hR,her⟩ := start_error φ m J hα hb
  refine ⟨R+C+A+A,min γ η/769,by positivity,by positivity,?_⟩
  filter_upwards [hspread,Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*Real.pi)] with N hs hg h₁ h₂
  intro s b ha he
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
  refine error_spread hgp hgu hC hA hR hγ hη
    (hs ha.origin rfl (full b) 0 (Nat.zero_le _) _ (start_region b))
    (hgauss (Seed.copy W 0) i (Real.exp_pos (start b)) (start_ratio W φ hc) (by linarith only [ht])) ?_
  intro z
  rw [start_tensor]
  exact her W b hc hclear hπ ht hgu hm z

end Critical.Shield.Method
