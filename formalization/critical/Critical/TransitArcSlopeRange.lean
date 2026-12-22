import Critical.TransitArcCenterCost

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D
open TwoLoop.Return.Difference Shield.Method.Vary.Gauge Shield.Alarm.Mass.Force
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N H C D E a b : ℝ} {V W U : Grid 4 → Ω → ℝ} {X Y : Ω → ℝ}


variable {G : ℝ → Grid 4 → Ω → ℝ} {M : ℝ → ℝ} {s t d L : ℝ}

def UpperSlope (μ : Measure Ω) (V W : Grid 4 → Ω → ℝ) (a D : ℝ) : Prop :=
  ∀ k, lowProbe k → Integrable (V k) μ ∧ ∃ F : Ω → ℝ,
    Integrable F μ ∧ (∀ z, 0 ≤ F z) ∧ (∀ z, V k z - W k z ≤ a + F z) ∧
      (∫ z, F z ∂μ) ≤ D

theorem UpperSlope.between (h : UpperSlope μ V W a D) (g : UpperSlope μ W V (-b) D) :
    CenterCost μ V W a (3*D+(a-b)) := by
  intro k hk
  obtain ⟨hi,F,hf,hp,hl,hF⟩ := h k hk
  obtain ⟨hj,G,hg,_,hr,hG⟩ := g k hk
  have hh := (hi.sub' (hj.add (integrable_const a))).abs
  have ht := integral_mono hh (((hf.const_mul 2).add hg).add (integrable_const (a-b)))
    (fun z => by
      change |V k z - (W k z + a)| ≤ 2*F z + G z + (a-b)
      rw [abs_le]
      constructor <;> linarith only [hp z,hl z,hr z])
  simp only [Pi.add_apply] at ht
  have hy : Integrable (fun z => 2*F z + G z) μ := (hf.const_mul 2).add hg
  rw [integral_add hy (integrable_const (a-b)),
    integral_add (hf.const_mul 2) hg,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at ht
  refine ⟨hi,hj,ht.trans ?_⟩
  linarith only [hF,hG]

structure SlopeRange (μ : Measure Ω) (G : ℝ → Grid 4 → Ω → ℝ)
    (M : ℝ → ℝ) (a b C D L : ℝ) : Prop where
  size : ∀ x ∈ Icc a b, M x ∈ Icc 0 C
  bound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, UpperSlope μ (G x) (G y) ((y-x)*M x) (D+|y-x| * L)

theorem SlopeRange.successor (h : SlopeRange μ G M a b C D L)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hd : t-s = d) (hp : 0 ≤ d) :
    CenterCost μ (G s) (G t) (d*M s) (3*(D+d*L)+d*(M s-M t)) := by
  have hh := h.bound s hs t ht
  have hg := h.bound t ht s hs
  rw [hd,abs_of_nonneg hp] at hh
  rw [abs_sub_comm,hd,abs_of_nonneg hp,← neg_sub t s,hd,neg_mul] at hg
  rw [mul_sub]
  exact hh.between hg

theorem SlopeRange.path (h : SlopeRange μ G M a b C D L) (hp : 0 ≤ d)
    (n : ℕ) (hn : a+(n:ℝ)*d ≤ b) :
    ∃ c : ℝ, CenterCost μ (G a) (G (a+(n:ℝ)*d)) c
      ((n:ℝ)*(3*(D+d*L))+d*(M a-M (a+(n:ℝ)*d))) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_self,mul_zero]
    simp only [Nat.cast_zero,zero_mul,add_zero] at hn
    refine ⟨0,fun k hk => ?_⟩
    have hi := (h.bound a (left_mem_Icc.mpr hn) a (left_mem_Icc.mpr hn) k hk).1
    exact ⟨hi,hi,by simp⟩
  | succ n ih =>
    push_cast at hn ⊢
    have hl : a+(n:ℝ)*d ≤ a+((n:ℝ)+1)*d := by linarith only [hp]
    obtain ⟨c,hc⟩ := ih (hl.trans hn)
    have h₀ : a ≤ a+(n:ℝ)*d := le_add_of_nonneg_right (by positivity)
    have ht := h.successor ⟨h₀,hl.trans hn⟩ ⟨h₀.trans hl,hn⟩ (by ring : a+((n:ℝ)+1)*d-(a+n*d) = d) hp
    exact ⟨_,hc.chain ht (le_of_eq (by ring))⟩

theorem SlopeRange.pair (h : SlopeRange μ G M a b C D L) (hab : a ≤ b)
    {n : ℕ} (hn : 0 < n)
    (he : 3*(n:ℝ)*D+3*(b-a)*L+(b-a)/(n:ℝ)*C ≤ E) :
    ∃ c : ℝ, CenterCost μ (G a) (G b) c E := by
  let d := (b-a)/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hn'.le
  have hh : (n:ℝ)*d = b-a := mul_div_cancel₀ _ hn'.ne'
  have ht : a+(n:ℝ)*d = b := by rw [hh]; ring
  obtain ⟨c,hc⟩ := h.path hp n ht.le
  rw [ht] at hc
  refine ⟨c,fun k hk => ?_⟩
  obtain ⟨hi,hj,hk'⟩ := hc k hk
  refine ⟨hi,hj,hk'.trans (le_trans ?_ he)⟩
  have hu : M a-M b ≤ C := (sub_le_self _ (h.size b (right_mem_Icc.mpr hab)).1).trans
    (h.size a (left_mem_Icc.mpr hab)).2
  exact add_le_add (le_of_eq (by linear_combination 3*L*hh)) (mul_le_mul_of_nonneg_left hu hp)

end Critical.LinearFlow.Meter
