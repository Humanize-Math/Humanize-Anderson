import PaperAlignment.PowerPeakTable
import PaperAlignment.PowerPeakClosed
import PaperAlignment.PowerPeakLocal
import PaperAlignment.PowerMicroCluster
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Classical Metric

structure Table (s : Gauge W φ m B A) (I : Type) where
  level : I → ℕ
  time : I → ℝ
  bound : ∀ i, level i ≤ s.grid.k
  arc : ∀ i, time i ∈ s.grid.arc (level i)
  past : ∀ i, time i ≤ -β*A

variable {I : Type} [DecidableEq I] [Fintype I] {U : Table s I}

def Table.flare (U : Table s I) (h : s.Room (-A,x,0)) (p : UnitTorus) (D d : ℝ)
    (i : I) := {z | U.level i < s.grid.k ∧
      Hot (h.contact (U.bound i) (U.arc i)) z p (Real.exp (U.time i)) D d}

def Table.meet (U : Table s I) (h : s.Room (-A,x,0)) (p : UnitTorus) (D d : ℝ)
    (i : I) := {z | Hot (h.contact (U.bound i) (U.arc i)) z p (Real.exp (U.time i)) D d}

def Table.excess (U : Table s I) (h : s.Room (-A,x,0)) (D d : ℝ)
    (K : ℕ) := {z | ∃ p : UnitTorus, z ∈ Excess (U.meet h p D d) Finset.univ K}

theorem Table.thick_net (U : Table s I) (h : s.Room (-A,x,0))
    {K L : ℕ} (ht : ThinTable U.time Finset.univ L)
    (hε : Real.exp (-(2*A)) ≤ Real.sqrt s.startTime) :
    ∀ z ∈ U.excess h D d (K+L), ∃ p : UnitTorus, ∀ y, dist p y ≤ Real.exp (-(2*A)) →
      z ∈ Excess (U.flare h y (D+1) d) Finset.univ K := by
  rintro z ⟨p,hp⟩
  refine ⟨p,?_⟩
  intro y hy
  let R := Finset.univ.filter (fun i => z ∈ U.meet h p D d i)
  let T := Finset.univ.filter (fun i => z ∈ U.flare h y (D+1) d i)
  let E := Finset.univ.filter (fun i => -β*A ≤ U.time i ∧ U.time i ≤ -β*A+1)
  have he : E.card ≤ L := ht (-β*A)
  have hs : R ⊆ T ∪ E := by
    intro i hi
    have hu := U.past i
    refine Finset.mem_union.mpr ?_
    rcases (U.bound i).eq_or_lt with h₀|h₀
    · have h₁ := (U.arc i).1
      rw [h₀,show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at h₁
      exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,by linarith⟩)
    obtain ⟨hi,v,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hi
    have hr : dist p y ≤ Real.exp (U.time i) := hy.trans (hε.trans
      ((Real.sqrt_le_sqrt (s.grid.start.ge.trans
        (s.grid.increasing (Nat.zero_le _) h₀.le))).trans (FlatBoard.terminal_after h₀ (U.arc i)).1))
    · refine .inl (Finset.mem_filter.mpr ⟨hi,h₀,v,?_,?_,h₃⟩)
      · exact (dist_triangle _ p _).trans_lt ((add_lt_add_of_lt_of_le h₁ hr).trans_eq (by ring))
      exact (dist_triangle _ p _).trans_lt ((add_lt_add_of_lt_of_le h₂ hr).trans_eq (by ring))
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  change K+L < R.card at hp
  change K < T.card
  omega
end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Classical Metric Board.Green
variable {I : Type} [DecidableEq I] [Fintype I]

theorem localized_panel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*ζ₀.val) B)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hD : 0 < D) (hd : 0 < d) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ M κ : ℝ, 0 < κ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
      ∀ {I : Type} [DecidableEq I] [Fintype I] (U : Table s I) (p : UnitTorus),
      ∃ E, InBalls W p U.time M κ A ζ₀.val E ∧
        ∀ i, U.flare h p D d i ≤ᵐ[ν₀] E i := by
  obtain ⟨M,hM,hloc⟩ := finite_enclosure W φ m B family.profiles hD hd
  filter_upwards [all_peak_crop W φ m hB family (ζ₀:=ζ₀) hc hh hδ hu hD
    (by positivity : 0 < d/4)] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨κ,hκ,hpeak⟩ := hJ
  refine ⟨M,κ,hκ,?_⟩
  filter_upwards [hloc,hpeak,eventually_ge_atTop (2*Real.pi/β)] with A hl hp hπ
  intro s x h hx hf I _ _ U p
  have he (i : I) : ∃ E : Set (ℕ → Ω),
      (MeasurableSet[(rawInfo W (closedBall p (M*Real.exp (U.time i)))).space] E ∧
        ∀ F, MeasurableSet[(rawInfo W (closedBall p (κ*Real.exp (U.time i)))).space] F →
          (ν₀).real (E ∩ F) ≤ Real.exp (-κ*A)*(ν₀).real F + Real.exp (-ζ₀.val*A)) ∧
      U.flare h p D d i ≤ᵐ[ν₀] E := by
    by_cases hj : U.level i < s.grid.k
    case neg =>
      refine ⟨∅,⟨by simp,?_⟩,?_⟩
      · intro F hF
        rw [empty_inter,measureReal_empty]
        exact add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) (Real.exp_pos _).le
      exact .of_forall fun z hz => (hj hz.1).elim
    have hs : Alarm.Thermal.Slender (U.time i) := by
      refine ⟨Real.exp_le_one_iff.mpr ((U.past i).trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)),?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (U.past i)) (by positivity)) ?_
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [(div_le_iff₀ q.beta).mp hπ,Real.add_one_le_exp (β*A)]
    obtain ⟨E,hE,h₀,h₁⟩ := hl h hj (U.arc i) hs p
    refine ⟨E,⟨hE,?_⟩,h₀.mono (fun z hz h' => hz h'.2)⟩
    intro F hF
    have ho := hp h hx hf hj (U.arc i) p p F hF
    refine le_trans ?_ (ho.trans (add_le_add le_rfl (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [depth_pos ζ₀]) s.pos.le))))
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (h₁.mono (fun z hz h' => ⟨hz h'.1,h'.2⟩)))
  choose E h₁ h₂ using he
  exact ⟨E,h₁,h₂⟩
end Critical.Shield.Method.Vary.Gauge.Room
end


noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial Spatial.PulsePeak Shot Classical
open Spatial.Deep (Depth depth_pos)

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem T_clusters_tables (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ) (L:ℕ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ H : ℕ, ∀ D₁ : ℝ, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
          ∀ (size : Fin l → ℕ) (U : ∀ i, Table s (Fin (size i))),
          (∀ i, (size i:ℝ) ≤ A^D₁) → (∀ i, ThinTable (U i).time Finset.univ L) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
          ∀ z ∉ E, ∀ i : Fin l, ∀ p : UnitTorus, 
            (Finset.univ.filter (fun a => z ∈ (U i).meet h p D d a)).card ≤ H := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  let ζ₀ : Depth := ⟨max 0 Q + 11,by linarith only [le_max_left 0 Q]⟩
  have hz : 0 ≤ 64*ζ₀.val := mul_nonneg (by norm_num) (depth_pos ζ₀).le
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hz,
    eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  filter_upwards [localized_panel W φ m hb b (ζ₀:=ζ₀) hp hh hδ hu
    (by positivity : 0 < D+1) hd] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨M,κ,hκ,ho⟩ := hj
  obtain ⟨K,n,hn,hK⟩ := rare_table (W:=W) hκ M ζ₀.val
  let C := K*((n+1)*L)
  refine ⟨C+L,fun D₁ => ?_⟩
  filter_upwards [ho,hK D₁,Board.Micro.tau_lower W B,eventually_ge_atTop ((1024/β)^2)]
    with A hlocal hrare hτ hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro l hl size U hsz ht
  let F (i : Fin l) := (U i).excess h D d (C+L)
  have he (i : Fin l) : (ν₀).real (F i) ≤ Real.exp (-(ζ₀.val-10)*A) := by
    refine collect_net A ζ₀.val s.pos.le (ν₀) ?_ ((U i).thick_net h (ht i) (hτ s))
    intro p
    obtain ⟨E,hE,hbound⟩ := hlocal h hx hf (U i) p
    exact hrare hE (ht i) (by rw [Finset.card_univ,Fintype.card_fin];exact hsz i) hbound
  let V := ⋃ i, F i
  refine ⟨toMeasurable (ν₀) V,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    change (ν₀).real V ≤ _
    refine (measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change A + -(max 0 Q+11-10)*A ≤ -Q*A
    linarith only [mul_le_mul_of_nonneg_right (le_max_right 0 Q) s.pos.le]
  intro z hz i p
  exact le_of_not_gt fun h' => hz (subset_toMeasurable _ V (Set.mem_iUnion.mpr ⟨i,p,h'⟩))
end Critical.Shield.Method.Vary.Gauge.Room
end
