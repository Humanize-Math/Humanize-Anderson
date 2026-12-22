import Critical.AlarmColumnBase

/-! Initial localized column. The normalized fourth moment is bounded
at a fixed site, while decorrelation only needs a completion radius
of order log N in units of the microscopic radius. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance colStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}





namespace Mass

variable {Z : Type} [MeasurableSpace Z]

def startWidth (α n : ℝ) := 4/α*Real.log n

structure StartColumn (μ : Measure Z) (V : Z → UnitTorusOperator) (x n M K E α : ℝ) : Prop where
  fourth : StartFourth μ V x (Real.sqrt n*Real.exp x^2) M
  mixes : ColumnMix μ (evaluation μ V x) (K/Real.exp x^2) (E/Real.exp x^2)
    (startWidth α n) α (Real.exp x)

end Mass

local notation "σ" => 10*q.setup.δ

theorem Course.Born.initial_column {C γ A D : ℝ}
    (h : p.Born W φ L B c) (hmv : MovingProbes m)
    (hk : Slope σ κ) (hh : ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)), Traces w C γ hw hG)
    (hj : 0 < p.r.k) (hπ : 2*Real.pi*Real.sqrt p.τ ≤ 1)
    (hd : 0 ≤ D) (hD : ∀ y, ‖initialNoiseTest φ p.i.positive y‖ ≤ D/p.i.ε^2)
    (hi : p.i.strength ≤ 2*Real.pi) (hc : |c-1| * p.i.ε^2*Real.sqrt p.i.length ≤ A)
    (hH : 0 < startWidth (sampleRate γ κ/8) p.i.length)
    (hpad : Real.sqrt p.τ + m.padding φ p.i p.r 0 ≤
      startWidth (sampleRate γ κ/8) p.i.length*Real.sqrt p.τ/12)
    {x : ℝ} (hx : Real.exp x = Real.sqrt p.τ)
    {V : Space Ω → UnitTorusOperator} (hV : Observable V) (hv : p.RealizedColumn 0 x V) :
    StartColumn (supply P) V x p.i.length (fourthPrice C γ σ κ A D)
      (2*sampleSize C γ σ κ) (sampleError C γ σ κ (startJet σ κ)) (sampleRate γ κ/8) := by
  unfold Course.RealizedColumn at hv
  rw [radiusTime,hx] at hv
  obtain ⟨N,i,ξ,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let w := Real.sqrt (micro L B i)
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  have hw : 0 < w := Real.sqrt_pos.mpr (micro_pos start.hl start.hb i)
  have he : w^2 = micro L B i := Real.sq_sqrt (micro_pos start.hl start.hb i).le
  have hu : w ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow,he,← r.start]
    exact r.unit _ (Nat.zero_le _)
  have hh' : r.t 0 = w^2 := r.start.trans he.symm
  have hb := base_clipped i B c d 0 start.hl start.hb hm
  obtain ⟨e,he₁,_,he₂⟩ := snapshots i m r B c hn 0 hG fit start.good hp hb hj hw hh'.le
    (hh'.ge.trans (r.step _ hj).1)
  have hs (u) : (e u).U = (base i B c d 0).V u := he₁ u
  have ha (u) : StartSite (e u) κ := by
    refine ⟨hw,hu,mul_pos (by norm_num) q.setup.pos,hk.1,
      hk.2 hw hu hπ hG (e u) (he₂ u),?_,?_⟩
    · rw [hs]
      exact ⟨clampedPotential B i.strength i.ε (u 0) -
        ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ),rfl⟩
    · rw [hs,he]
      exact hb u
  have h₀ (z) : V z = (e (m.data W φ i r 0 z)).effective := by
    obtain ⟨f,hf,hz⟩ := hv z
    change f.U = (base i B c d 0).V (m.data W φ i r 0 z) at hf
    have hu : f.U = (e (m.data W φ i r 0 z)).U := hf.trans (hs (m.data W φ i r 0 z)).symm
    exact hz.symm.trans (response_eq hu)
  have hn' : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hi : (0:ℕ) < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show (1:ℕ) ≤ ⌊i.length⌋₊ from hi)
  have ht := hh hw hu hπ hG
  have hδ : 0 < σ := mul_pos (by norm_num) q.setup.pos
  let b := (cover hw).some
  have hl : m.cost r ⌊i.length⌋₊ 0 ≤ startWidth (sampleRate γ κ/8) i.length*w/8 := by
    rw [cost,Finset.range_zero,Finset.sum_empty]
    exact div_nonneg (mul_nonneg hH.le hw.le) (by norm_num)
  have hE (R : ℝ) (_ : startWidth (sampleRate γ κ/8) i.length/4 ≤ R) :
      sampleError C γ σ κ (startJet σ κ) * Real.exp (-(sampleRate γ κ)*(R/2)) ≤
      sampleError C γ σ κ (startJet σ κ)*Real.exp (-(4*(sampleRate γ κ/8)*R)) :=
    le_of_eq (by ring_nf)
  obtain ⟨hmix,hcenter⟩ := medium_column W φ hmv hj hn' 0 hV e he₁ h₀ (fun u => (ha u).transfer)
    b hw hδ hk.1 hH hx ht hpad hl le_rfl (startJet_nonneg hδ κ)
    (fun u v l => start_delta (ha v) (ha u) b l) hE
  refine ⟨⟨hV,?_,fourthPrice_nonneg _ _ _ _ _ _,hcenter,?_⟩,?_⟩
  · exact mul_pos (Real.sqrt_pos.mpr i.length_pos) (sq_pos_of_pos (Real.exp_pos _))
  · rw [hx]
    exact raw_fourth W φ e b hs ha start.hb.le hD hw ht hx h₀
      (noise_bound start.hl start.hb hd hi hc)
  · rw [hx]
    exact hmix

theorem Visit.Retained.start_column_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B A : ℝ) (hmv : MovingProbes m) :
    ∃ M K E α : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ 0 ≤ E ∧ 0 < α ∧
    ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (_ : v.p.Origin W φ L B) {c : ℝ}, v.p.Born W φ L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      StartColumn (supply P) (r.field 0 (r.logRadius 0)) (r.logRadius 0) n M K E α := by
  have hδ : 0 < σ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hk⟩ := slope hδ
  obtain ⟨C,γ,hc,hγ,hh⟩ := sample_cost
  obtain ⟨D,hD,hφ⟩ := φ.exists_initialNoiseTest_scale
  let α := sampleRate γ κ/8
  have hα : 0 < α := div_pos (sampleRate_pos hγ hk.1) (by norm_num)
  have ht : Tendsto (startWidth α) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (div_pos (by norm_num) hα)
  refine ⟨fourthPrice C γ σ κ A D,2*sampleSize C γ σ κ,
    sampleError C γ σ κ (startJet σ κ),α,fourthPrice_nonneg _ _ _ _ _ _,
    mul_nonneg zero_le_two (sampleSize_pos hc.le hδ _ _),
    sampleError_pos hc.le hδ (startJet_nonneg hδ _) _ _,hα,?_⟩
  filter_upwards [eventually_ge_atTop (2*Real.pi),eventually_ge_atTop (2*(φ.radius+3)),
    ht.eventually (eventually_ge_atTop (12*(1+m.separation φ L B)))] with n hπ hε hM
  intro scope v r h c hb he hi hc'
  subst n
  let i := v.p.i
  have ha : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hu : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [ha,hε]
  have hπ' : 2*Real.pi*Real.sqrt v.p.τ ≤ 1 := by
    have hu : 2*Real.pi*i.ε ≤ 1 := (le_div_iff₀ i.positive).mp (by linarith only [ha,hπ])
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hu
    rw [hb.time]
    exact Real.sqrt_le_iff.mpr ⟨i.positive.le,micro_sq_le h.start.hl h.start.hb i⟩
  have hj : 0 < v.p.r.k := lt_of_le_of_lt (Nat.zero_le _) v.inside
  have hpad := hb.padding hj (le_refl (8*m.separation φ L B))
  have hτ : 0 < v.p.τ := v.p.r.start ▸ v.p.r.pos 0
  have hx : Real.exp (r.logRadius 0) = Real.sqrt v.p.τ := by
    rw [r.log_first,Real.exp_log (Real.sqrt_pos.mpr hτ)]
  refine hb.initial_column hmv hk (fun {_} hw hu hπ {_} hG => hh hw hu hπ hG)
    hj hπ' hD (hφ i.ε i.positive hu) hi hc' ?_ ?_ hx
    (r.observable h (Nat.zero_le _) r.start_left)
    (r.experiment h (Nat.zero_le _) r.start_left)
  · exact lt_of_lt_of_le (by have := m.separation_pos φ L B; positivity) hM
  · have hm := mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg v.p.τ)
    change Real.sqrt v.p.τ + m.padding φ v.p.i v.p.r 0 ≤
      startWidth α v.p.i.length*Real.sqrt v.p.τ/12
    linarith only [hm,hpad]

end Critical.Shield.Alarm
