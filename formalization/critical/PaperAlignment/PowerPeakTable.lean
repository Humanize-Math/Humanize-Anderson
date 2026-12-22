import PaperAlignment.PowerPeakBridge

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {t : I → ℝ} {S : Finset I}
  {K L n : ℕ} {u v A D d H M κ : ℝ}

def ThinTable (t : I → ℝ) (S : Finset I) (L : ℕ) :=
  ∀ a : ℝ, (S.filter (fun i => a ≤ t i ∧ t i ≤ a+1)).card ≤ L

def Spaced (t : I → ℝ) (S : Finset I) (n : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i + n ≤ t j ∨ t j + n ≤ t i

theorem ThinTable.subset (h : ThinTable t S L) {U : Finset I} (hu : U ⊆ S) :
    ThinTable t U L := by
  intro a
  refine (Finset.card_le_card ?_).trans (h a)
  intro i hi
  exact Finset.mem_filter.mpr ⟨hu (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩

theorem ThinTable.interval (h : ThinTable t S L) (a : ℝ) (n : ℕ) :
    (S.filter (fun i => a ≤ t i ∧ t i ≤ a+n)).card ≤ (n+1)*L := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero,zero_add,one_mul]
    refine (Finset.card_le_card ?_).trans (h a)
    intro i hi
    obtain ⟨hs,h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hs,h₁,by linarith⟩
  | succ n ih =>
    let F (c b : ℝ) := S.filter (fun i => c ≤ t i ∧ t i ≤ b)
    have hs : F a (a+(n+1:ℕ)) ⊆ F a (a+n) ∪ F (a+n) (a+n+1) := by
      intro i hi
      obtain ⟨hs,h₁,h₂⟩ := Finset.mem_filter.mp hi
      push_cast at h₂
      refine Finset.mem_union.mpr ?_
      rcases le_total (t i) (a+n) with hl | hr
      · exact .inl (Finset.mem_filter.mpr ⟨hs,h₁,hl⟩)
      exact .inr (Finset.mem_filter.mpr ⟨hs,hr,by linarith⟩)
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add ih (h (a+n))).trans_eq (Nat.succ_mul _ _).symm))

theorem ThinTable.select (h : ThinTable t S L) (n K : ℕ)
    (hc : K*((n+1)*L) < S.card) :
    ∃ U ⊆ S, U.card = K ∧ Spaced t U n := by
  induction K generalizing S with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp [Spaced]⟩
  | succ K ih =>
    obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image S t (Finset.card_pos.mp
      (Nat.zero_le _ |>.trans_lt hc))
    let U := S.filter (fun j => t j + n < t i)
    let V := S.filter (fun j => t i - n ≤ t j ∧ t j ≤ t i - n + n)
    have hV : V.card ≤ (n+1)*L := h.interval _ _
    have hs : S ⊆ U ∪ V := by
      intro j hj
      refine Finset.mem_union.mpr ?_
      by_cases hh : t j + n < t i
      · exact .inl (Finset.mem_filter.mpr ⟨hj,hh⟩)
      exact .inr (Finset.mem_filter.mpr ⟨hj,by linarith,by linarith only [hMax j hj]⟩)
    have hu : U ⊆ S := Finset.filter_subset _ _
    have hb : K*((n+1)*L) < U.card := by
      have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      rw [Nat.succ_mul] at hc
      omega
    obtain ⟨T,ht,he,hp⟩ := ih (h.subset hu) hb
    have hl (j) (hj : j ∈ T) : t j + n < t i := (Finset.mem_filter.mp (ht hj)).2
    have hn : i ∉ T := fun h => (not_lt_of_ge (le_add_of_nonneg_right
      (Nat.cast_nonneg (α:=ℝ) n))) (hl i h)
    refine ⟨insert i T,Finset.insert_subset hi (ht.trans hu),?_,?_⟩
    · rw [Finset.card_insert_of_not_mem hn,he]
    intro a ha b hb' hne
    rcases Finset.mem_insert.mp ha with rfl|ha₁ <;>
      rcases Finset.mem_insert.mp hb' with rfl|hb₁
    · exact (hne rfl).elim
    · exact .inr (hl _ hb₁).le
    · exact .inl (hl _ ha₁).le
    exact hp _ ha₁ _ hb₁ hne
end Critical.Shield.Spatial.PulsePeak
end


noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {t : I → ℝ} {S : Finset I}
  {K L n : ℕ} {u v A D d H M κ : ℝ}

open Metric

def OnList (E : I → Set (ℕ → Ω)) (S : Finset I) := ⋂ i ∈ S, E i

def InBalls (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : UnitTorus) (t : I → ℝ) (M κ A H : ℝ) (E : I → Set (ℕ → Ω)) :=
  ∀ i, MeasurableSet[(rawInfo W (closedBall p (M*Real.exp (t i)))).space] (E i) ∧
    ∀ F, MeasurableSet[(rawInfo W (closedBall p (κ*Real.exp (t i)))).space] F →
      (ν₀).real (E i ∩ F) ≤ Real.exp (-κ*A)*(ν₀).real F + Real.exp (-H*A)

theorem InBalls.intersection {E : I → Set (ℕ → Ω)} {p : UnitTorus}
    (h : InBalls W p t M κ A H E) (hκ : 0 < κ) (ha : 0 ≤ A)
    (hn : 0 < n) (hM : M ≤ κ*Real.exp n) (hs : Spaced t S n) :
    (ν₀).real (OnList E S) ≤ (Real.exp (-κ*A))^S.card + S.card*Real.exp (-H*A) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · simp [he,OnList]
    obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image S t hne
    let T := S.erase i
    have hu : T ⊆ S := Finset.erase_subset _ _
    have ht : Spaced t T n := fun j hj k hk => hs _ (hu hj) _ (hu hk)
    have hh := ih T (Finset.erase_ssubset hi) ht
    have hm : MeasurableSet[(rawInfo W (closedBall p (κ*Real.exp (t i)))).space] (OnList E T) := by
      refine MeasurableSet.biInter T.countable_toSet (fun j hj => ?_)
      have ht' : t j + n ≤ t i := by
        rcases hs _ (hu hj) _ hi (Finset.mem_erase.mp hj).1 with hl|hr
        · exact hl
        have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
        linarith only [hMax _ (hu hj),hr,hn']
      have hR : M*Real.exp (t j) ≤ κ*Real.exp (t i) := by
        refine (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le).trans ?_
        rw [mul_assoc,← Real.exp_add,add_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht') hκ.le
      exact rawInfo_mono (closedBall_subset_closedBall hR) _ (h j).1
    have he : OnList E S = E i ∩ OnList E T := by
      exact (congrArg (OnList E) (Finset.insert_erase hi).symm).trans
        (Finset.set_biInter_insert _ _ _)
    have hc : S.card = T.card + 1 := (Finset.card_erase_add_one hi).symm
    rw [he,hc,pow_succ,Nat.cast_add,Nat.cast_one]
    refine ((h i).2 _ hm).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) le_rfl).trans ?_)
    have hl := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) ha)
    have hv := mul_le_of_le_one_left
      (by positivity : 0 ≤ (T.card:ℝ)*Real.exp (-H*A)) hl
    linarith only [hv]
end Critical.Shield.Spatial.PulsePeak
end


noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {t : I → ℝ} {S : Finset I}
  {K L n : ℕ} {u v A D d H M κ : ℝ}

open Classical Metric

def Excess (Y : I → Set (ℕ → Ω)) (S : Finset I) (K : ℕ) :=
  {z | K < (S.filter (fun i => z ∈ Y i)).card}

theorem InBalls.excess [Fintype I] {E Y : I → Set (ℕ → Ω)} {p : UnitTorus}
    (h : InBalls W p t M κ A H E) (hκ : 0 < κ) (ha : 0 ≤ A)
    (hn : 0 < n) (hM : M ≤ κ*Real.exp n) (ht : ThinTable t S L)
    (hy : ∀ i, Y i ≤ᵐ[ν₀] E i) (K : ℕ) :
    (ν₀).real (Excess Y S (K*((n+1)*L))) ≤
      S.card^K * ((Real.exp (-κ*A))^K + K*Real.exp (-H*A)) := by
  let V := (S.powersetCard K).filter (fun T => Spaced t T n)
  have he : Excess Y S (K*((n+1)*L)) ≤ᵐ[ν₀] (⋃ T ∈ V, OnList E T : Set (ℕ → Ω)) := by
    filter_upwards [ae_all_iff.mpr hy] with z hz hs
    let U := S.filter (fun i => z ∈ Y i)
    have hu : U ⊆ S := Finset.filter_subset _ _
    obtain ⟨T,ht',hc,hp⟩ := (ht.subset hu).select n K hs
    refine Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨ht'.trans hu,hc⟩,hp⟩) ?_
    exact Set.mem_iInter₂.mpr (fun i hi => hz i (Finset.mem_filter.mp (ht' hi)).2)
  have hc : V.card ≤ S.card^K := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_pow _ _
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hb (T) (hT : T ∈ V) : (ν₀).real (OnList E T) ≤
      (Real.exp (-κ*A))^K + K*Real.exp (-H*A) := by
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hT
    have hh := h.intersection hκ ha hn hM hp
    rwa [(Finset.mem_powersetCard.mp hu).2] at hh
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
end Critical.Shield.Spatial.PulsePeak
end


noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {t : I → ℝ} {S : Finset I}
  {K L n : ℕ} {u v A D d H M κ : ℝ}

open Classical Metric

theorem rare_table (hκ : 0 < κ) (M H : ℝ) :
    ∃ K n : ℕ, 0 < n ∧ ∀ D : ℝ, ∀ᶠ A in atTop, ∀ {I : Type} [DecidableEq I] [Fintype I]
      {t : I → ℝ} {S : Finset I} {L : ℕ} {E Y : I → Set (ℕ → Ω)} {p : UnitTorus},
      InBalls W p t M κ A H E → ThinTable t S L → (S.card:ℝ) ≤ A^D →
      (∀ i, Y i ≤ᵐ[ν₀] E i) →
      (ν₀).real (Excess Y S (K*((n+1)*L))) ≤ Real.exp (-(H-2)*A) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (H/κ)
  obtain ⟨n,hn,hN⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (M/κ)))).exists
  have hn' : M ≤ κ*Real.exp n := (div_le_iff₀' hκ).mp hN
  refine ⟨K,n,hn,?_⟩
  intro D
  have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D*K) 1 zero_lt_one
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1+K:ℝ))] with A ha hp hk
  intro I _ _ t S L E Y p h ht hc hy
  refine (h.excess hκ hp.le hn hn' ht hy K).trans ?_
  have h₁ : (S.card:ℝ)^K ≤ Real.exp A := by
    refine (pow_le_pow_left₀ (by positivity) hc K).trans ?_
    rw [neg_mul,one_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul,
      Real.rpow_mul hp.le,Real.rpow_natCast] at ha
    exact ha.le
  have h₂ : (Real.exp (-κ*A))^K ≤ Real.exp (-H*A) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hκ).mp hK).le hp.le]
  have h₃ : (Real.exp (-κ*A))^K+K*Real.exp (-H*A) ≤ Real.exp A*Real.exp (-H*A) := by
    refine (add_le_add h₂ le_rfl).trans ?_
    exact (by rw [add_mul,one_mul] : Real.exp (-H*A)+K*Real.exp (-H*A) =
      (1+K:ℝ)*Real.exp (-H*A)).le.trans (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)
  refine (mul_le_mul h₁ h₃ (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,←Real.exp_add]
  congr 1;ring

theorem collect_net (A H : ℝ) (ha : 0 ≤ A) (μ : Measure (ℕ → Ω)) [IsFiniteMeasure μ]
    {E : Set (ℕ → Ω)} {Y : UnitTorus → Set (ℕ → Ω)}
    (hy : ∀ p : UnitTorus, μ.real (Y p) ≤ Real.exp (-(H-2)*A))
    (h : ∀ z ∈ E, ∃ p : UnitTorus, ∀ y, dist p y ≤ Real.exp (-(2*A)) → z ∈ Y y) :
    μ.real E ≤ Real.exp (-(H-10)*A) := by
  have hp := Real.exp_pos (-(2*A))
  have hu : Real.exp (-(2*A)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨b⟩ := Seed.cover hp
  have hc : (b.n:ℝ) ≤ Real.exp (8*A) := by
    have hh := b.number hp hu
    rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(-(2*A)) = -(8*A) by push_cast;ring,
      Real.exp_neg (8*A),← div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hh
    exact hh
  have hs : E ⊆ ⋃ i, Y (b.center i) := by
    intro z hz
    obtain ⟨p,hp⟩ := h z hz
    exact Set.mem_iUnion.mpr ⟨b.label p,hp _ (b.near p)⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => hy (b.center i))).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add];congr 1;ring
end Critical.Shield.Spatial.PulsePeak
end
