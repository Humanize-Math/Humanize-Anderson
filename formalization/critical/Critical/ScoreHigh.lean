import Critical.ScoreConstants
import Critical.JointHighComplete

/-! The positive-height alternative uses only the common kernel decay
and the covariance budget before selecting the mass window. -/
noncomputable section
namespace Critical.Shield.Method.SelectionBounds
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open PointCut Set Alarm.Mass.Force Point.High

section
open PointCut.Look

private theorem extract_large {K η N : ℝ} (h :
    ¬ ∀ (a : Course (Space Ω) m), a.i.length = N → AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        Past a P j rates e K → FirstAt a P j x → Above a P j x K η e) :
    ∃ b : Look Ω m, b.N = N ∧ b.Valid W φ L B J rates e K ∧ η ≤ b.z ∧ b.violation P e := by
  by_contra hn
  apply h
  intro a ha he g A j hj x hx hcap hsafe past first z hz u v hsep
  by_contra hp
  let b : Look Ω m := ⟨a,j,x,u,v,z⟩
  have hh := max_le_iff.mp hz.1
  refine hn ⟨b,ha,⟨he,hj,hx,hcap,hsafe,past,first,⟨hh.2,hz.2⟩,hsep⟩,hh.1,?_⟩
  have heq : (fun ω => (1+b.distance)^16*b.Y ω) =
      fun ω => physicalRoughKernelEnvelope (peeling x) (Real.exp x) (courseField a j x ω) u v := by
    funext ω
    unfold Y distance physicalRoughKernelEnvelope
    dsimp only [b]
    ring
  unfold violation
  simp_rw [show ∀ ω, (1+b.distance)^16*b.Y ω =
    physicalRoughKernelEnvelope (peeling x) (Real.exp x) (courseField a j x ω) u v from
    fun ω => congrFun heq ω]
  exact lt_of_not_ge hp

private theorem sequence_large {H : ℝ} (h : ¬ PositiveFrom W φ m L B J rates e H) :
    ∃ (K t : ℝ) (v : ℕ → Look Ω m), H ≤ K ∧ t ∈ Ioc 0 e.z ∧
      Tendsto (fun n => (v n).N) atTop atTop ∧ Tendsto (fun n => (v n).z) atTop (𝓝 t) ∧
      (∀ n, (v n).Valid W φ L B J rates e K) ∧ ∀ n, (v n).violation P e := by
  unfold PositiveFrom at h
  obtain ⟨K,h⟩ := not_forall.mp h
  obtain ⟨_,h⟩ := _root_.not_imp.mp h
  obtain ⟨hK,h⟩ := _root_.not_imp.mp h
  obtain ⟨η,h⟩ := not_forall.mp h
  obtain ⟨hη,h⟩ := _root_.not_imp.mp h
  have hh (n : ℕ) : ∃ b : Look Ω m, (n:ℝ) ≤ b.N ∧ b.Valid W φ L B J rates e K ∧
      η ≤ b.z ∧ b.violation P e := by
    obtain ⟨N,hN,hs⟩ := frequently_atTop.mp (not_eventually.mp h) n
    obtain ⟨b,hb,hb'⟩ := extract_large hs
    exact ⟨b,hN.trans_eq hb.symm,hb'⟩
  choose v hn hv hl hp using hh
  have he (n) : (v n).z ∈ Icc η e.z := ⟨hl n,(hv n).window.2⟩
  obtain ⟨t,ht,ρ,hρ,hh⟩ := isCompact_Icc.tendsto_subseq he
  refine ⟨K,t,v ∘ ρ,hK,⟨hη.trans_le ht.1,ht.2⟩,?_,hh,fun n => hv _,fun n => hp _⟩
  exact (tendsto_atTop_mono hn tendsto_natCast_atTop_atTop).comp hρ.tendsto_atTop


end

theorem common_positive (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (rates : Contact.Rates) (hm : m.Profiles) (hmv : MovingProbes m)
    (hT : TalentiSharpSobolev4) :
    ∃ c > 0, ∀ (J : ℝ) (e : TailRange), e.z ≤ 1 → e.c ≤ c →
      ∃ H, PositiveFrom W φ m L B J rates e H := by
  obtain ⟨A,b,_,hb,hk⟩ := common_kernel
    (W := W) (φ := φ) (L := L) (B := B) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hβ := q.setup.beta
  obtain ⟨c,hc,h⟩ := no_failure (supply P) hT (by norm_num : (0:ℝ) < 1/16)
    (inv_nonneg.mpr hβ.le) hb A (Look.budget_nonneg rates)
  refine ⟨min c (min (β/8) 1),by positivity,?_⟩
  intro J e hu he
  obtain ⟨he,h₁,h₂⟩ := (show e.c ≤ c ∧ e.c ≤ β/8 ∧ e.c ≤ 1 by
    simpa only [le_min_iff] using he)
  have hc' : e.c < min (β/4) 3 := lt_min (by linarith only [h₁,hβ]) (by linarith only [h₂])
  obtain ⟨H,_,ha⟩ := Look.observed W φ m L B J rates hm hmv e hu hc'
  refine ⟨H,?_⟩
  by_contra hn
  obtain ⟨K,t,v,hK,ht,hN,hz,ho,hw⟩ := sequence_large hn
  obtain ⟨ρ,hρ,w⟩ := ha hK ht hN hz ho
  refine h e.c ⟨e.rate,he⟩ t ⟨ht.1,ht.2.trans hu⟩ (N := fun n => (v (ρ n)).N)
    (z := fun n => (v (ρ n)).z) (Y := fun n => (v (ρ n)).Y)
    (r := fun n => (v (ρ n)).distance) (hN.comp hρ.tendsto_atTop)
    (hz.comp hρ.tendsto_atTop) ?_ w (fun n => hw _)
  filter_upwards [(hN.comp hρ.tendsto_atTop).eventually hk] with n hh
  intro ω
  have hp := ho (ρ n)
  have he := (hh rfl hp.record hp.level hp.arc).2.2 (peeling (v (ρ n)).x)
    (by unfold radiusTime; ring) ω
  exact he _ _



end Critical.Shield.Method.SelectionBounds
