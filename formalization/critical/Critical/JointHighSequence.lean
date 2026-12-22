import Critical.JointHighSelection
import Critical.JointResidualStep

/-! Compact extraction for positive heights of the actual physical
course. Observation times, endpoints and levels may all vary. -/
noncomputable section
namespace Critical.Shield.Method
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


namespace PointCut
open Set Alarm.Mass.Force Point.High

structure Look (Ω : Type) [MeasurableSpace Ω] (m : Method q.setup) where
  a : Course (Space Ω) m
  j : ℕ
  x : ℝ
  u : UnitTorus
  v : UnitTorus
  z : ℝ

namespace Look

variable (b : Look Ω m)

def N := b.a.i.length
def distance := dist b.u b.v / Real.exp b.x

def Y (ω : Space Ω) :=
  (Real.exp b.x)^6 *
    ‖physicalHeatSmoothedKernel (peeling b.x) (courseField b.a b.j b.x ω) (b.u,b.v)‖

def violation (P : ProbabilityMeasure Ω) (e : TailRange) :=
  Real.exp (-(e.c*b.N*b.z^2)) <
    (supply P).real {ω | 3*b.z/4 < (1+b.distance)^16*b.Y ω}

structure Valid (b : Look Ω m) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B J : ℝ) (rates : Contact.Rates)
    (e : TailRange) (K : ℝ) : Prop where
  record : AdmissibleRecord W φ q m L B J b.a
  level : b.j ≤ b.a.r.k
  arc : b.x ∈ b.a.r.arc b.j
  cap : let g := coupling b.a.i.strength b.a.i.ε
        nearCap b.a P (rates.height φ β J * g^2) g b.j b.x
  safe : priorSafe b.a P b.j
  past : Past b.a P b.j rates e K
  first : FirstAt b.a P b.j b.x
  window : b.z ∈ Icc (roughThreshold e.f b.N 4) e.z
  near : b.distance ≤ K*(1+|Real.log b.z|)

private theorem extract {K η N : ℝ} (h :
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

theorem sequence (h : ¬ Positive W φ m L B J rates e) :
    ∃ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K ∧ t ∈ Ioc 0 e.z ∧
      Tendsto (fun n => (v n).N) atTop atTop ∧ Tendsto (fun n => (v n).z) atTop (𝓝 t) ∧
      (∀ n, (v n).Valid W φ L B J rates e K) ∧ ∀ n, (v n).violation P e := by
  unfold Positive at h
  obtain ⟨K,h⟩ := not_forall.mp h
  obtain ⟨hK,h⟩ := _root_.not_imp.mp h
  obtain ⟨η,h⟩ := not_forall.mp h
  obtain ⟨hη,h⟩ := _root_.not_imp.mp h
  have hh (n : ℕ) : ∃ b : Look Ω m, (n:ℝ) ≤ b.N ∧ b.Valid W φ L B J rates e K ∧
      η ≤ b.z ∧ b.violation P e := by
    obtain ⟨N,hN,hs⟩ := frequently_atTop.mp (not_eventually.mp h) n
    obtain ⟨b,hb,hb'⟩ := extract hs
    exact ⟨b,hN.trans_eq hb.symm,hb'⟩
  choose v hn hv hl hp using hh
  have he (n) : (v n).z ∈ Icc η e.z := ⟨hl n,(hv n).window.2⟩
  obtain ⟨t,ht,ρ,hρ,hh⟩ := isCompact_Icc.tendsto_subseq he
  refine ⟨K,t,v ∘ ρ,hK,⟨hη.trans_le ht.1,ht.2⟩,?_,hh,fun n => hv _,fun n => hp _⟩
  exact (tendsto_atTop_mono hn tendsto_natCast_atTop_atTop).comp hρ.tendsto_atTop

end Look
def Profiles (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (V D : ℝ) : Prop :=
  ∀ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K → t ∈ Ioc 0 e.z →
    Tendsto (fun n => (v n).N) atTop atTop → Tendsto (fun n => (v n).z) atTop (𝓝 t) →
    (∀ n, (v n).Valid W φ L B J rates e K) →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∃ s : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) V (e.c*t^2),
        Reached s (1/16) D (fun n => (v (ρ n)).z)
          (fun n => (v (ρ n)).distance) (fun n => (v (ρ n)).Y)

theorem positive (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hT : TalentiSharpSobolev4) {V D : ℝ} (hv : 0 ≤ V) (hd : 0 ≤ D) :
    ∃ c > 0, ∀ (rates : Contact.Rates) (e : TailRange), e.z ≤ 1 → e.c ≤ c →
      PointCut.Profiles W φ m L B J rates e V D → Positive W φ m L B J rates e := by
  obtain ⟨A,b,_,hb,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨c,hc,h⟩ := no_failure (supply P) hT (by norm_num : (0:ℝ) < 1/16) hd hb A hv
  refine ⟨c,hc,?_⟩
  intro rates e hu he ha
  by_contra hn
  obtain ⟨K,t,v,hK,ht,hN,hz,ho,hw⟩ := Look.sequence hn
  obtain ⟨ρ,hρ,w⟩ := ha K t v hK ht hN hz ho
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

end PointCut
end Critical.Shield.Method

