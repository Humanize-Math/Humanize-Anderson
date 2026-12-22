import PaperAlignment.PowerPeakComplete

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


variable {z : ℕ → Ω}

def NearCell (r : Mesh s A τ) (Y F : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω))
    (M : ℝ) (z : ℕ → Ω) :=
  ∀ j < r.k, ∀ i, z ∈ F j i → ∃ u,
    dist ((r.tiles j).center i) ((r.tiles j).center u) < M*Real.sqrt (r.t (j+1)) ∧ z ∈ Y j u

theorem NearCell.count (h : NearCell r Y F M z) (hM : 0 < M) {j : ℕ} (hj : j < r.k)
    {x : UnitTorus} {b b' : ℝ} (hb : b + M*Real.sqrt (r.t (j+1)) ≤ b') :
    (((r.tiles j).litNear (fun i => z ∈ F j i) x b).card:ℝ) ≤
      (((r.tiles j).litNear (fun i => z ∈ Y j i) x b').card:ℝ)*(2*M+1)^4 := by
  let t := r.tiles j
  let w := Real.sqrt (r.t (j+1))
  let I := t.litNear (fun i => z ∈ F j i) x b
  let U := t.litNear (fun i => z ∈ Y j i) x b'
  let L (u : Fin t.n) := Finset.univ.filter (fun i : Fin t.n => t.center u ∈ ball (t.center i) (M*w))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (r.unit _ hj)
  have hl (u : Fin t.n) : ((L u).card:ℝ) ≤ (2*M+1)^4 := by
    have hh := t.overlap hw hu hM (t.center u)
    simp only [Set.indicator,Finset.sum_boole] at hh
    exact hh
  have hsub : I ⊆ U.biUnion L := by
    intro i hi
    obtain ⟨hl,hm⟩ := (t.litNear_iff _ _ _ _).mp hi
    obtain ⟨u,hd,hh⟩ := h _ hj _ hm
    refine Finset.mem_biUnion.mpr ⟨u,(t.litNear_iff _ _ _ _).mpr ⟨?_,hh⟩,?_⟩
    · exact lt_of_le_of_lt (dist_triangle _ (t.center i) _) ((add_lt_add hl hd).trans_le hb)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_ball.mpr ((dist_comm _ _).trans_lt hd)⟩
  have hp := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine (Nat.cast_le.mpr hp).trans ?_
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum (fun u _ => hl u)).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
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
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

variable {Y F : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)} {J : ℕ} {K C : ℝ} 


variable {z : ℕ → Ω}


theorem NearCell.tally (hd₀ : 0 ≤ d) (h : NearCell r Y F M z) (hM : 0 < M) (hA : M+4 ≤ A)
    (hC : 0 ≤ C) (hy : Tally r Y J (d+1) K C c z) :
    Tally r F J d (K*(2*M+1)^4) (C*(M+1)^4*(2*M+1)^4) c z := by
  let L := (2*M+1)^4
  have hL : 0 < L := by unfold L; positivity
  have hn : 1 ≤ A := by linarith
  have hp := zero_lt_one.trans_le hn
  have hd : 0 < A^d := Real.rpow_pos_of_pos hp d
  have he : A^(d+1) = A^d*A := Real.rpow_add_one hp.ne' _
  have hh : A^d ≤ A^(d+1) := (le_mul_of_one_le_right hd.le hn).trans_eq he.symm
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨t,ht,ht'⟩ := hy.1 x
    -- The level bound is needed only for a fixed enlargement of a cell.
    refine ⟨t,ht,?_⟩
    intro j hj i hx hz
    obtain ⟨u,hu,hu'⟩ := h j hj i hz
    refine ht' j hj u ((dist_triangle _ ((r.tiles j).center i) _).trans
      ((add_le_add hx hu.le).trans ?_)) hu'
    rw [←add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hc : ⌈d+1⌉₊ = ⌈d⌉₊+1 := Nat.ceil_add_one hd₀
    have h₀ := one_le_pow₀ (n:=2*⌈d⌉₊+2) hn
    rw [hc,show 2*(⌈d⌉₊+1)+2=2*⌈d⌉₊+2+2 by omega,pow_add A (2*⌈d⌉₊+2) 2]
    have h₁ : 1+M ≤ A^2 := by nlinarith only [hA,hn]
    linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans h₀),
      mul_le_mul_of_nonneg_right h₀ hM.le]
  · intro x b hb
    let V (t : ℝ) := (Finset.range r.k).filter (fun j =>
      b/(A^t) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ A^t*b)
    have hv : V d ⊆ V (d+1) := by
      intro j hj
      obtain ⟨hj,h₀,h₁⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,(div_le_div_of_nonneg_left hb.le hd hh).trans h₀,
        h₁.trans (mul_le_mul_of_nonneg_right hh hb.le)⟩
    let G (j) := (((r.tiles j).litNear (fun i => z ∈ Y j i) x (4*A^(d+1)*b)).card:ℝ)
    have hg (j) (hj : j ∈ V d) :
        (((r.tiles j).litNear (fun i => z ∈ F j i) x (4*A^d*b)).card:ℝ) ≤ G j * L := by
      obtain ⟨hj,_,hu⟩ := Finset.mem_filter.mp hj
      refine h.count hM (Finset.mem_range.mp hj) ?_
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left hu hM.le,
        mul_le_mul_of_nonneg_right hA (mul_pos hd hb).le,mul_pos hd hb,
        mul_pos hM (mul_pos hd hb)]
    refine (Finset.sum_le_sum hg).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => Nat.cast_nonneg _)).trans
        (hy.2.1 x b hb)) hL.le
  intro j hj x b hb
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hb' : 0 < b := hw.trans_le hb
  have h₀ : b ≤ (M+1)*b := by linarith only [mul_pos hM hb']
  refine (h.count (x:=x) (b':=4*((M+1)*b)) hM hj ?_).trans ?_
  · linarith only [mul_le_mul_of_nonneg_left hb hM.le,mul_pos hM hb']
  refine (mul_le_mul_of_nonneg_right (hy.2.2 _ hj x _ (hb.trans h₀)) hL.le).trans ?_
  have h₁ := one_le_pow₀ (n:=4) (show (1:ℝ) ≤ M+1 by linarith)
  rw [mul_div_assoc,mul_pow]
  unfold L at hL ⊢
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC) hL.le]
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


def rightAlerts (h : s.Room w) (D d : ℝ) (j : ℕ) (i : Fin (s.grid.tiles j).n) :
    Set (ℕ → Ω) :=
  if hj : j < s.grid.k then
    {z | Hot (h.contact hj (show s.grid.logPoint (j+1) ∈ s.grid.arc (j+1) from
        ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩)) z ((s.grid.tiles j).center i)
      (Real.sqrt (s.grid.t (j+1))) D d}
  else ∅

def doubleAlerts (h : s.Room w) (D d : ℝ) (j : ℕ) (i : Fin (s.grid.tiles j).n) :
    Set (ℕ → Ω) :=
  h.heatAlerts D d j i ∪ h.alarmCell j i ∪ h.rightAlerts D d j i ∪
    h.nearTrigger j ((s.grid.tiles j).center i) D (Real.sqrt (s.grid.t (j+1)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem double_cover (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) (hD : 0 < D) (hd : 0 < d) :
    ∃ L > 0, ∀ {A : ℝ}, 2*Real.pi/β ≤ A → ∀ {m : Method q.setup}
        {s : Gauge W φ m B A} {w : Input} (h : s.Room w) (z : ℕ → Ω),
      NearCell s.grid (fun j i => h.heatAlerts D (d/2) j i ∪ h.alarmCell j i)
        (h.doubleAlerts D d) L z := by
  obtain ⟨M,hM,hcover⟩ := right_trigger (W:=W) (φ:=φ) (B:=B) q hD hd
  let L := D+M+2
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro A hπ m s w h z j hj i hz
  let T := s.grid.tiles j
  let p := T.center i
  let r := Real.sqrt (s.grid.t (j+1))
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hc : z ∈ h.heatAlerts D (d/2) j i ∪ h.alarmCell j i ∨
      z ∈ h.nearTrigger j p (D+M) r := by
    have force {V : ℝ} (hV : V ≤ D+M) (hz : z ∈ h.nearTrigger j p V r) :
        z ∈ h.nearTrigger j p (D+M) r := by
      obtain ⟨u,hu,hh⟩ := hz
      exact ⟨u,hu.trans (mul_le_mul_of_nonneg_right hV hr.le),hh⟩
    rw [doubleAlerts,rightAlerts,dif_pos hj,heatAlerts,dif_pos hj] at hz
    rw [heatAlerts,dif_pos hj]
    rcases hz with ((⟨u,hu,hv,he⟩|hm)|hz)|hz
    · exact .inl (.inl ⟨u,hu,hv,(half_lt_self hd).trans he⟩)
    · exact .inl (.inr hm)
    swap
    · exact .inr (force (le_add_of_nonneg_right hM.le) hz)
    let t := s.grid.logPoint (j+1)
    have ht : t ∈ s.grid.arc j := s.grid.arc_right j
    have ht'₀ : Real.exp t = Real.sqrt (s.grid.t (j+1)) := by
      unfold t
      rw [Mesh.logPoint,min_eq_left hj,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
    have h₀ : t ≤ -β*A := (s.grid.logPoint_mono hj).trans_eq (final_radius (s.sample 0))
    have hs : Alarm.Thermal.Slender t := by
      refine ⟨Real.exp_le_one_iff.mpr (h₀.trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)),?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) (by positivity)) ?_
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [(div_le_iff₀ q.beta).mp hπ,Real.add_one_le_exp (β*A)]
    have ht' : t ∈ s.grid.arc (j+1) := ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩
    have hh := hcover h hj ht ht' ht'₀.symm hs p
    rw [ht'₀] at hh
    rcases hh hz with hv|he
    · exact .inr (force (le_add_of_nonneg_left hD.le) hv)
    exact .inl (.inl he)
  rcases hc with hc|⟨u,hu,h₀⟩
  · exact ⟨i,(dist_self _).trans_lt (mul_pos hL hr),hc⟩
  refine ⟨T.label u,?_,Or.inr ?_⟩
  · have hn := T.near u
    refine (dist_triangle _ u _).trans_lt ((add_le_add ((dist_comm _ _).le.trans hu) hn).trans_lt ?_)
    change (D+M)*r+r < L*r
    unfold L
    linarith
  have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j (T.label u)
  apply he.subset
  rw [Method.active,Paint.active_iff]
  refine ⟨u,rfl,?_⟩
  rw [Rule.equation]
  exact h₀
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

/-- The scheduled cells are tested for the actual smoothed kernel on both sides
and for the actual physical mask together. One exceptional event covers
all centers, all reference radii and all scheduled layers. -/
theorem T_clusters_scheduled_both (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (H : ℕ) (K C c : ℝ), 0 < H ∧ 0 < K ∧ 0 < C ∧ 0 < c ∧
      ∀ D₁ : ℝ, 0 ≤ D₁ → ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 4*Real.exp (-Q*A) ∧
          ∀ z ∉ E, Tally s.grid (h.doubleAlerts D d) H D₁ K C c z := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  filter_upwards [T_clusters_scheduled_joint W φ β hβ hu Q hD (half_pos hd) hσ hlim] with B hb
  obtain ⟨q,m,hg,ho⟩ := hb
  refine ⟨q,m,hg,?_⟩
  obtain ⟨L,hL,hcov⟩ := double_cover W φ q B hD hd
  filter_upwards [ho] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨H,K,C,c,hH,hK,hC,hc,hcount⟩ := hj
  refine ⟨H,K*(2*L+1)^4,C*(L+1)^4*(2*L+1)^4,c,hH,by positivity,by positivity,hc,?_⟩
  intro D₁ hD₁
  filter_upwards [hcount (D₁+1),eventually_ge_atTop (L+4),eventually_ge_atTop (2*Real.pi/β)]
    with A ha hA hπ s x hx hf
  obtain ⟨h,E,hE,hp,he⟩ := ha s x hx hf
  exact ⟨h,E,hE,hp,fun z hz => NearCell.tally hD₁ (hcov hπ h z) hL hA hC.le (he z hz)⟩
end Critical.Shield.Method.Vary.Gauge.Room
end
