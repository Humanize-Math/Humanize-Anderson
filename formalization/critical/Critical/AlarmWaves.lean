import Critical.AlarmFilm

/-! Uniform conditional estimates of the actual retained medium.
The preceding induction supplies all probabilities of touching a late
mask. The only stochastic size input here is a pointwise rough moment. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {α β τ σ N n K w C γ B L : ℝ} {s : Setup β}
  {φ : UnitTorusMollifier} {i : Cutoff} {m : Method s} {r : Mesh s N (micro L B i)}

def DiagonalTail (α σ : ℝ) : Prop :=
  ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {t:ℝ} (ht:0<t), α*w^2 ≤ t → t ≤ σ*w^2 → 4*t≤1 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8)) (x:UnitTorus),
        let f := diagonal (matrixHeat G hG) (matrixKinetic G hG) (w^2) (physicalHeatDomain ht x)
        ‖f‖ ≤ A*w⁻¹^4 ∧ ∀ R:ℝ, 0 ≤ R → Close f x (R*w) (A*w⁻¹^4*Real.exp (-(γ*R)))

theorem DiagonalTail.sources (h : DiagonalTail α σ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t:ℝ} (ht:0<t), α*w^2 ≤ t → t ≤ σ*w^2 → 4*t≤1 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8)),
      Sources (matrixHeat G hG) (matrixKinetic G hG) w ht C γ := by
  obtain ⟨A,γ,hA,hγ,h⟩ := h
  let κ := 3*γ/2
  have hk : 0 ≤ κ := by unfold κ; positivity
  obtain ⟨B,hB,hb⟩ :=
    exists_norm_weighted_restricted_physicalHeatVector_le_interval (β := σ) hα hk
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C,γ,hC,hγ,?_⟩
  intro w hw hu hπ t ht hl hs hh G hG
  have h₂ : 2*t ≤ 1 := by linarith only [hh,ht]
  have hwgt (x) : ‖Decay.weight (screeningDistanceWeight x w κ) (physicalHeatVector ht x)‖ ≤
      C*w⁻¹^2 := by
    have hc := hb hw ht hu h₂ hl hs x Set.univ MeasurableSet.univ
    rw [restrictedTorusL2_univ] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hd : A*w⁻¹^4 ≤ C*w⁻¹^4 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have he := h hw hu hπ ht hl hs hh hG
  refine ⟨hC,hγ,fun x => (norm_le_radially_weighted hw hu hk x _).trans (hwgt x),
    fun x => (he x).1.trans hd,?_,?_⟩
  · intro x R _
    have hc := close_source hw hu hk R (hwgt x)
    rw [show -(2*κ/3)*R = -(γ*R) by unfold κ;ring,mul_comm (Real.exp _)] at hc
    exact hc
  · intro x R hR
    obtain ⟨v,hv,hv',hv''⟩ := (he x).2 R hR
    exact ⟨v,hv,hv',hv''.trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)⟩

theorem padded (m : Method s) (φ : UnitTorusMollifier) (hl : 0 ≤ L) (hb : 0 < B)
    {j : ℕ} (hj : j < r.k) (hw : 0 < w) (ht : r.t j ≤ w^2) :
    m.padding φ i r j ≤ m.separation φ L B * w := by
  have hh : Real.sqrt (r.t (j+1)) ≤ 2*w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (r.drift _ hj).2.trans ?_
    have h := mul_le_mul_of_nonneg_right s.small (r.pos j).le
    linarith only [h,ht,r.pos j]
  have ha := m.separation_bound φ i r hl hb (le_refl 1) j hj
  rw [mul_one] at ha
  have hc := m.cellRadius_pos r zero_lt_one j
  linarith only [ha,hc,mul_le_mul_of_nonneg_left hh (m.separation_pos φ L B).le]

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) (L B : ℝ)

/-- The cut may lie between two mesh radii. All exposure estimates
use only the layers strictly before the retained state. -/
def Course.Blended {s : Setup β} {m : Method s} (p : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (hα : 0 < α) (C γ : ℝ) : Prop :=
  ∀ (k : ℕ), k < p.r.k → ∀ {w : ℝ} (hw : 0 < w), p.r.t k ≤ w^2 → w^2 ≤ p.r.t (k+1) →
    (∀ l < k, ∀ b, (law P : Measure (Space Ω)).real (p.site l b).event ≤
      Real.exp (-(β/2)*p.i.length)) →
    ∀ (b : ∀ z, Stage p.a ((p.pre k).A z) (w^2) (10*s.δ)),
    let U (z : Space Ω) := (p.pre k).V z
    let V (z : Space Ω) := -U z + U z * (b z).R * U z
    ∀ _k : Kernel (supply P) V (mul_pos hα (sq_pos_of_pos hw)),
      Mixing (supply P) V (mul_pos hα (sq_pos_of_pos hw)) w C γ

theorem physical_mixing (hα : 0 < α) (hd : DiagonalTail (α/2) (2*α)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ n : ℝ in atTop,
    ∀ {N : ℝ} {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (r : Mesh q.setup N (micro L B i)),
      Fits q.setup N ⌊i.length⌋₊ m.width.B → Start φ (Seed.copy W 0) q.setup L B N i →
      Seed.Principal (matrixKinetic G hG) → |c-1| ≤ L/i.ε^2 → n = i.length →
      ∀ {u : ℝ} (hu : 0 < u), u ∈ Set.Icc (α/2) (2*α) →
        Course.Blended (physical W φ m L B N i c x hG hn r) P hu C γ := by
  obtain ⟨A,b,hA,hb,hs⟩ := hd.sources (half_pos hα)
  let δ := 10*q.setup.δ
  have hd' : 0 < δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hκ,hloc⟩ := matrix_localize hd' (by unfold heatCost; positivity : 0 ≤ heatCost)
  let g := decayRate β b κ
  let D := (3+Real.exp g)*entryCost δ A κ
  let K := tapeRange m (m.separation φ L B)
  have hg : 0 < g := decayRate_pos q.setup.beta hb hκ
  have hD : 0 ≤ D := by unfold D entryCost; positivity
  have hK : 0 ≤ K := by
    have := m.dependency_pos
    have := m.separation_pos φ L B
    unfold K tapeRange
    positivity
  refine ⟨(Fintype.card (Fin 2 → Bool):ℝ)*cumulantWeightSum (Fin 2)*D^2,g/(K+2),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cumulantWeightSum_nonneg _)) (sq_nonneg _),
    by positivity,?_⟩
  filter_upwards [spill_cost q.setup,coarse_scales q.setup (mul_pos (by norm_num : (0:ℝ)<2) hα),
    eventually_ge_atTop (1:ℝ)] with n hc hh hn'
  intro N i c x G hG hn r fit start hp hm he u hu hu'
  subst n
  intro j hj w hw hw₁ hw₂ ha b U V k
  change j < r.k at hj
  change r.t j ≤ w^2 at hw₁
  change w^2 ≤ r.t (j+1) at hw₂
  have hw₃ : w ≤ Real.exp (-(β/2*i.length)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [sq (Real.exp _),← Real.exp_add]
    exact (hw₂.trans (r.last _ hj)).trans
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left start.high q.setup.beta.le]))
  obtain ⟨hw₄,hπ,hα',_⟩ := hh hw hw₃
  have hw₅ : 4*(u*w^2) ≤ 1 := by
    linarith only [hα',mul_le_mul_of_nonneg_right hu'.2 (sq_nonneg w)]
  have he := hs hw hw₄ hπ (mul_pos hu (sq_pos_of_pos hw))
    (mul_le_mul_of_nonneg_right hu'.1 (sq_nonneg w))
    (mul_le_mul_of_nonneg_right hu'.2 (sq_nonneg w)) hw₅ hG
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  obtain ⟨p,hp',_,hcost⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hw hw₁ hw₂
  have hn₁ : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊i.length⌋₊ by simpa using Nat.floor_mono hn')
  have hn₂ := Nat.floor_le i.length_pos.le
  let data := m.data W φ i r j
  have hU (z) : (p (data z)).U = (m.live W φ i r B c d a hn j).start.V z := by
    rw [hp']
    unfold data
    cases j with
    | zero => rfl
    | succ j' => exact m.same_potential W φ i r B c d a hn (j'+1) z j' (Nat.le_succ j') (fun _ => true)
  have hV (z) : V z = (p (data z)).effective :=
    snapshot_match i m r B c hn j W φ p hp' z (b z)
  have ha' (l : ℕ) (hl : l < j) (b) := (measureReal_mono
    (m.alarms W r a hn (original W φ i B c d) l b)).trans (ha l hl b)
  have hmix := physical_proxies W φ i m r B c d a hn j k hn₁ hn₂ hj hw hw₄ hw₁ hκ
    (m.separation_pos φ L B).le (padded m φ start.hl start.hb hj hw hw₁)
    (hc r start.low hn hn₂) ha' (fun z => p (data z)) hU hV
    (fun z => hloc hw hw₄ hπ hG _ (hcost _)) he
  exact hmix.mixing k hw hD hK hg

variable {W φ L B m}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem Visit.Retained.weighted (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hp : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop)
    {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hα : 0 < α) (he : Tendsto u atTop (𝓝 α))
    (hd : DiagonalTail (α/2) (2*α))
    {A : ℝ} (hA : 0 < A) {p : ℕ}
    (hr : ∀ᶠ n in atTop, Rough (law P : Measure (Space Ω)) (step n).effective
      (mul_pos (hu n) (b n).positive) (length b n^(-20:ℝ)*(b n).radius)
      (2*roughThreshold A (length b n) p)) :
    ∃ (d : ℕ) (H : ℝ), 0 ≤ H ∧ ∀ᶠ n in atTop,
      weighted_integral (law P : Measure (Space Ω)) (step n).effective
        (mul_pos (hu n) (b n).positive) (length b n^(-20:ℝ)*(b n).radius) ≤
          H*(1+Real.log (length b n))^d*length b n^(-1:ℝ) := by
  obtain ⟨C,γ,hC,hγ,hM⟩ := physical_mixing W φ m L B hα hd
  obtain ⟨D,hD,hI⟩ := crude hγ hC hA p
  have hh : ∀ᶠ n in atTop, u n ∈ Set.Icc (α/2) (2*α) :=
    he.eventually (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨2*p+4*3+8,D,hD,?_⟩
  filter_upwards [hr,hl.eventually hM,hl.eventually (eventually_ge_atTop (1:ℝ)),hh]
    with n hn hm hn' hi
  let v := b n
  let z := step n
  have hc : v.p.Blended P (hu n) C γ := by
    suffices ∀ p : Course (Space Ω) m, p.Origin W φ L B → length b n = p.i.length →
        p.Blended P (hu n) C γ from this _ (h n) rfl
    rintro p ⟨N,i,c,x,G,hG,hs,r,fit,start,hp,hm',_,rfl⟩ he'
    exact hm (x := x) hG hs r fit start hp hm' he' (hu n) hi
  have ha (l) (hl : l < z.k) (i) :
      (law P : Measure (Space Ω)).real (v.p.site l i).event ≤
        Real.exp (-(β/2)*v.p.i.length) := by
    have hh := v.prior_cost (h n).regular l (hl.trans_le z.prior) i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have hw := mul_pos (Real.rpow_pos_of_pos v.p.i.length_pos (-20)) v.radius_pos
  obtain ⟨k⟩ := z.physical_kernel (h n) hp (mul_pos (hu n) v.positive)
  exact hI k hw hn' hn (hc z.k (z.prior.trans_lt v.inside) hw z.start z.next.le ha z.stage k)

end Critical.Shield.Alarm

