import PaperAlignment.PowerPeakDensity
import PaperAlignment.PowerPeakLocal
import PaperAlignment.PowerPeakClosed
import PaperAlignment.PowerMicroCluster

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
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

variable {Y F : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)} {J : ℕ} {K C : ℝ} 

def Tally (r : Mesh s A τ) (Y : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω))
    (J : ℕ) (d K C c : ℝ) (z : ℕ → Ω) :=
  PointCount r Y (A^(2*⌈d⌉₊+2)-2) J z ∧ PolynomialCount r Y d K z ∧ AllRadii r Y C c z

theorem Tally.mono {z : ℕ → Ω} (h : Tally r Y J d K C c z)
    (hy : ∀ j < r.k, ∀ i, z ∈ F j i → z ∈ Y j i) :
    Tally r F J d K C c z := by
  have hh (j) (hj : j < r.k) (x : UnitTorus) (b : ℝ) :
      (((r.tiles j).litNear (fun i => z ∈ F j i) x b).card:ℝ) ≤
        (((r.tiles j).litNear (fun i => z ∈ Y j i) x b).card:ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hl,hm⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hi
    exact ((r.tiles j).litNear_iff _ _ _ _).mpr ⟨hl,hy _ hj _ hm⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨t,ht,ht'⟩ := h.1 x
    exact ⟨t,ht,fun j hj u hx hf => ht' j hj u hx (hy j hj u hf)⟩
  · intro x b hb
    exact (Finset.sum_le_sum (fun j hj => hh j
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) x (4*A^d*b))).trans (h.2.1 x b hb)
  intro j hj x b hb
  exact (hh _ hj _ _).trans (h.2.2 _ hj x b hb)

theorem tally_transfer (h : ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-H*A) ∧
      ∀ z ∉ E, Tally r Y J d K C c z)
    (hy : ∀ j < r.k, ∀ i, F j i ≤ᵐ[ν₀] Y j i) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-H*A) ∧
      ∀ z ∉ E, Tally r F J d K C c z := by
  obtain ⟨E,hE,hp,he⟩ := h
  have hh : ∀ᵐ z ∂ν₀, ∀ j < r.k, ∀ i, z ∈ F j i → z ∈ Y j i := ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun hj => ae_all_iff.mpr fun i => hy _ hj i
  let V := {z | ¬ ∀ j < r.k, ∀ i, z ∈ F j i → z ∈ Y j i}
  have hv : (ν₀).real V = 0 := by rw [Measure.real,show (ν₀) V = 0 from ae_iff.mp hh, ENNReal.toReal_zero]
  let T := E ∪ V
  refine ⟨toMeasurable (ν₀) T,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real,measure_toMeasurable]
    exact (measureReal_union_le E V).trans (by rw [hv,add_zero];exact hp)
  intro z hz
  have hn := not_or.mp (show z ∉ T from fun h => hz (subset_toMeasurable _ T h))
  exact (he _ hn.1).mono (not_not.mp hn.2)
end Critical.Shield.Spatial.PulsePeak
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


open Board.Green
open Classical Metric

def heatAlerts (h : s.Room w) (D d : ℝ) (j : ℕ) (i : Fin (s.grid.tiles j).n) :
    Set (ℕ → Ω) :=
  if hj : j < s.grid.k then
    {z | Hot (h.contact hj.le (s.grid.arc_right j)) z ((s.grid.tiles j).center i)
      (Real.sqrt (s.grid.t (j+1))) D d}
  else ∅

theorem at_scheduled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*ζ₀.val) B)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hD : 0 < D) (hd : 0 < d) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ M κ c : ℝ, 0 < M ∧ 0 < κ ∧ 0 < c ∧ c ≤ β ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
      ∃ E, ArrayLocal W s.grid E M κ c ζ₀.val ∧ ∀ j < s.grid.k, ∀ i,
        h.heatAlerts D d j i ≤ᵐ[ν₀] E j i := by
  obtain ⟨M,hM,hloc⟩ := finite_enclosure W φ m B family.profiles hD hd
  filter_upwards [all_peak_crop W φ m hB family (ζ₀:=ζ₀) hc hh hδ hu hD
    (by positivity : 0 < d/4)] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨κ,hκ,hpeak⟩ := hJ
  have hh := depth_pos ζ₀
  let c := min β (min (κ/2) ζ₀.val)
  have hc : 0 < c := lt_min q.beta (lt_min (half_pos hκ) hh)
  have hc' : c ≤ κ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc'' : c ≤ ζ₀.val := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨M,κ,c,hM,hκ,hc,min_le_left _ _,?_⟩
  filter_upwards [hloc,hpeak,eventually_ge_atTop (2*Real.pi/β),eventually_ge_atTop (1/c)]
    with A hl hp hπ hA
  intro s x h hx hf
  have he (j) (i : Fin (s.grid.tiles j).n) :
      ∃ E, j < s.grid.k → Neighbour W ((s.grid.tiles j).center i)
        (Real.sqrt (s.grid.t (j+1))) M κ c ζ₀.val A E ∧
        h.heatAlerts D d j i ≤ᵐ[ν₀] E := by
    by_cases hj : j < s.grid.k
    case neg => exact ⟨∅,fun h => (hj h).elim⟩
    let t := s.grid.logPoint (j+1)
    have ht : t ∈ s.grid.arc j := s.grid.arc_right j
    have hr : Real.exp t = Real.sqrt (s.grid.t (j+1)) := by
      unfold t
      rw [Mesh.logPoint,min_eq_left hj,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
    have h₀ : t ≤ -β*A := (s.grid.logPoint_mono hj).trans_eq (final_radius (s.sample 0))
    have hs : Alarm.Thermal.Slender t := by
      refine ⟨Real.exp_le_one_iff.mpr (h₀.trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)),?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) (by positivity)) ?_
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [(div_le_iff₀ q.beta).mp hπ,Real.add_one_le_exp (β*A)]
    let p := (s.grid.tiles j).center i
    obtain ⟨E,hE,h₁,h₂⟩ := hl h hj ht hs p
    have h₃ (y : UnitTorus) (F : Set (ℕ → Ω))
        (hF : MeasurableSet[(rawInfo W (closedBall y (κ*Real.exp t))).space] F) :
        (ν₀).real (E ∩ F) ≤ Real.exp (-κ*A)*(ν₀).real F + Real.exp (-(48*ζ₀.val)*A) := by
      refine le_trans ?_ (hp h hx hf hj ht p y F hF)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
        (h₂.mono (fun z hz h' => ⟨hz h'.1,h'.2⟩)))
    refine ⟨E,fun _ => ?_⟩
    rw [heatAlerts,dif_pos hj]
    change Neighbour W p (Real.sqrt (s.grid.t (j+1))) M κ c ζ₀.val A E ∧
      {z | Hot (h.contact hj.le ht) z p (Real.sqrt (s.grid.t (j+1))) D d} ≤ᵐ[ν₀] E
    rw [←hr]
    refine ⟨⟨hE,?_,?_⟩,h₁⟩
    · have h₄ := h₃ p Set.univ (by simp)
      rw [inter_univ,show (ν₀).real Set.univ = 1 by simp [Measure.real],mul_one] at h₄
      have ha := s.pos
      have h₅ : 2 ≤ Real.exp (c*A) := by
        linarith only [(div_le_iff₀' hc).mp hA,Real.add_one_le_exp (c*A)]
      have hm (r : ℝ) (hr : 2*c ≤ r) : Real.exp (-r*A) ≤ Real.exp (-(2*c)*A) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) ha.le)
      refine h₄.trans ((add_le_add (hm κ (by linarith only [hc']))
        (hm (48*ζ₀.val) (by linarith only [hc'',hh]))).trans ?_)
      rw [←two_mul]
      refine (mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le).trans_eq ?_
      rw [←Real.exp_add];congr 1;ring
    intro y F hF
    exact (h₃ y F hF).trans (add_le_add (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hc',hκ]) s.pos.le))
      measureReal_nonneg) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hh]) s.pos.le)))
  choose E hE using he
  exact ⟨E,fun j hj i => (hE j i hj).1,fun j hj i => (hE j i hj).2⟩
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

theorem T_clusters_scheduled (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (H : ℕ) (K C c : ℝ), 0 < H ∧ 0 < K ∧ 0 < C ∧ 0 < c ∧
      ∀ D₁ : ℝ, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-Q*A) ∧
          ∀ z ∉ E, Tally s.grid (h.heatAlerts D d) H D₁ K C c z := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  let ζ₀ : Depth := ⟨max 0 Q + 10,by linarith only [le_max_left 0 Q]⟩
  have hz : 0 ≤ 64*ζ₀.val := mul_nonneg (by norm_num) (depth_pos ζ₀).le
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hz,
    eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  filter_upwards [at_scheduled W φ m hb b (ζ₀:=ζ₀) hp hh hδ hu hD hd] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨M,κ,c,hM,hκ,hc,hcβ,ho⟩ := hj
  obtain ⟨H,K,C,hH,hK,hC,hcount⟩ := grid_counts W q.setup (le_max_left 0 Q) hM hκ hc hcβ
  refine ⟨H,K,C,c/2,hH,hK,hC,half_pos hc,?_⟩
  intro D₁
  filter_upwards [ho,hcount D₁,eventually_ge_atTop ((1024/β)^2)] with A hlocal hgrid hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  obtain ⟨Y,hY,he⟩ := hlocal h hx hf
  have hp (j) (hj : j < s.grid.k) : ((s.grid.tiles j).n:ℝ) ≤ Real.exp (5*A) := by
    have hu' := cell_count s.grid j hj (by norm_num : (0:ℝ) ≤ 2+1) hb
      (record_length s.pos 0).ge s.pos.le (s.start 0).offset q.setup.short
    rwa [record_length] at hu'
  have hv := hgrid s.grid Y hp hY
  obtain ⟨E,hE,hp',hh⟩ := tally_transfer (r:=s.grid) (J:=H) (d:=D₁) (K:=K) (C:=C)
    (c:=c/2) (H:=max 0 Q) (P:=P) hv he
  refine ⟨E,hE,hp'.trans ?_,hh⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_max_right _ _)) s.pos.le)) (by norm_num)
end Critical.Shield.Method.Vary.Gauge.Room
end
