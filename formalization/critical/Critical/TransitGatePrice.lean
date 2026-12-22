import Critical.TransitGateRead

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitGatePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {q : Seed.Plan β} (m : Method q.setup) {N L B c x : ℝ}
  (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))


variable {K v C D : ℝ} {J p p' k : ℕ}


variable {m W φ i r hn hG}

theorem EndBill.sum_with {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {F : Z → ℝ} {a d : ℝ} {g : ℕ → Z → ℝ} {s : Finset ℕ}
    (h : ∀ k ∈ s, EndBill μ (g k) d)
    (he : ∀ z, |F z - ∑ k ∈ s, g k z| ≤ a) :
    |∫ z, F z ∂μ| ≤ a+(s.card:ℝ)*d := by
  classical
  choose! f hf ha hb using h
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrable_const a).add (integrable_finset_sum s hf)) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (ha k))] with z hz
    rw [Real.norm_eq_abs]
    have hh := abs_sub_le (F z) (∑ k ∈ s, g k z) 0
    rw [sub_zero,sub_zero] at hh
    exact hh.trans
      (add_le_add (he z) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k hk => hz k hk)))
  rw [integral_add' (integrable_const _) (integrable_finset_sum s hf),
    integral_const,measureReal_univ_eq_one,one_smul,integral_finset_sum _ hf]
  exact add_le_add le_rfl ((Finset.sum_le_sum hb).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))

def gateFactor (s : Seed.Plan β) := 4*(1/(5*s.setup.δ)^2+s.setup.loss.K)

theorem gate_price {T Y M N H k δ : ℝ}
    (ht : 0 < T) (hu : T ≤ 1) (hm : 0 ≤ M) (hn : 1 ≤ N) (hy : 0 ≤ Y) (hd : 0 < δ)
    (hk : k ≤ M*N) (he : |H| ≤ Y*((T/δ)*(T/δ))+k*(T^2*(1/N^3)*Y)) :
    |(1-Real.exp (-T))⁻¹^2*H| ≤ 4*(1/δ^2+M)*Y := by
  let G := 1-Real.exp (-T)
  have hg : 0 < G := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hs : T ≤ 2*G := by
    have hh : (T+1)*Real.exp (-T) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      exact Real.add_one_le_exp _
    refine le_trans (b := (T+1)*G) ?_ (mul_le_mul_of_nonneg_right (by linarith only [hu]) hg.le)
    unfold G
    linarith only [hh]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ G⁻¹^2*(Y*((2*G/δ)*(2*G/δ))+M*N*((2*G)^2*(1/N^3)*Y)) := by
      refine mul_le_mul_of_nonneg_left (he.trans ?_) (sq_nonneg _)
      gcongr
    _ = 4*(1/δ^2+M/N^2)*Y := by field_simp; ring
    _ ≤ _ := by gcongr; exact div_le_self hm (one_le_pow₀ hn)

theorem EndReady.reading_lip (h : m.EndReady W φ i r hG J p p' K C D x)
    (hc : m.EndReading W φ i r hn hG J p p' K x c)
    (hv : m.EndReading W φ i r hn hG J p p' K x v) :
    |m.terminalRead P (physical W φ m L B N i c x hG hn r) -
      m.terminalRead P (physical W φ m L B N i v x hG hn r)| ≤ gateFactor q*|v-c| := by
  by_cases he : v = c
  · rw [he,sub_self,abs_zero,sub_self,abs_zero,mul_zero]
  let a := m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn
  let f (c : ℝ) := (physical W φ m L B N i c x hG hn r).plainVector
  let F (c : ℝ) := fun z => (⟪zeroMode,f c z⟫_ℂ).re
  let pair := fun k => endPair q.setup.M (r.t (k+1)) (smoothAt r hn k)
    (a v) (a c) k (f c) (f v)
  have hi (k : ℕ) (hk : k ∈ Finset.range r.k) :
      EndBill (supply P) (pair k) ((r.t r.k)^2*(1/N^3)*|v-c|) :=
    h.bill hc hv he (Finset.mem_range.mp hk)
  have hp : ∀ z, |F c z - F v z - ∑ k ∈ Finset.range r.k, pair k z| ≤
      |v-c| * ((r.t r.k/(5*q.setup.δ))*(r.t r.k/(5*q.setup.δ))) := by
    intro z
    let Y := fun w => (m.live W φ i r B w (matrixKinetic G hG)
      (matrixHeat G hG) hn r.k).start.A z
    have inst (w : ℝ) (hw : m.EndReading W φ i r hn hG J p p' K x w) :
        ∃ t : Stage Screen.iso (Y w) (r.t r.k) (5*q.setup.δ), f w z = t.R zeroMode := by
      obtain ⟨t,ht⟩ := (h.sample hw z).inverse
      exact ⟨t,ht⟩
    obtain ⟨p,hp⟩ := inst c hc
    obtain ⟨d,hd⟩ := inst v hv
    let V := m.insert W φ i r B (matrixKinetic G hG) (matrixHeat G hG) hn
    have hh := terminal_pair (a := v-c) p d hp hd (fun k => V v k z - V c k z) r.k
      (m.live_shift W φ i r B (matrixKinetic G hG) (matrixHeat G hG) hn c v z)
    have hsum : F c z - F v z - (v-c)*(⟪f c z,f v z⟫_ℂ).re =
        ∑ k ∈ Finset.range r.k, pair k z := by
      refine hh.trans (Finset.sum_congr rfl fun k _ => ?_)
      dsimp only [V]
      rw [m.insert_eq,m.insert_eq]
      rfl
    rw [← hsum,sub_sub_cancel,abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul (h.sample hc z).norm (h.sample hv z).norm
        (norm_nonneg _) ((norm_nonneg _).trans (h.sample hc z).norm)))) (abs_nonneg _)
  have hs := EndBill.sum_with (F := fun z => F c z - F v z) hi hp
  rw [Finset.card_range] at hs
  let t := 1 - Real.exp (-r.t r.k)
  have hscale (d : ℝ) : (physical W φ m L B N i d x hG hn r).greenScale = t := by
    simp only [Course.greenScale,cutoffGreenSymbol,freeHeatSymbol,mul_one,div_one]
    rfl
  rw [terminalRead,terminalRead,hscale,hscale,← mul_sub,sub_sub_sub_cancel_right,
    ← integral_sub (entry_int (h.sample hc)) (entry_int (h.sample hv))]
  exact gate_price (r.pos _) h.short q.setup.loss.pos.le (by linarith only [h.min]) (abs_nonneg _)
    (by have := q.setup.pos; positivity) r.count hs

end Critical.Shield.Method

