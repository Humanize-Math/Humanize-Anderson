import Critical.StripAllInward
import PaperAlignment.ShapeMeanControl

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segRadialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force


private theorem seg_weaken_spread {F : Ends (Fin 1) → ℂ} {C K η : ℝ} (h : Spread γ (Real.exp x) C F)
    (hC : 0 ≤ C) (hK : C ≤ K) (hη : η ≤ γ) : Spread η (Real.exp x) K F := by
  intro z i j
  have hk := hC.trans hK
  exact (h z i j).trans (mul_le_mul
    (div_le_div_of_nonneg_right hK (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη
      (div_nonneg dist_nonneg (Real.exp_pos _).le)))) (Real.exp_pos _).le (by positivity))


theorem segment_outgoing_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = n →
      v.p.safe (supply P) v.j →
      let X := decision v
      |heightAt v.p P (v.j+1) X - heightAt v.p P v.j X| ≤ (n⁻¹)^3 := by
  obtain ⟨C,hC,hslot⟩ := incoming_slots q
  obtain ⟨K,γ,hK,hγ,hout⟩ := segment_outgoing_one W φ χ m L B hm
  obtain ⟨A,κ,hA,hκ,hin⟩ := segment_scan_one W φ χ m L B hm
  have hb : 0 ≤ max K A := le_max_of_le_left hK
  filter_upwards [hslot,hout,hin,completed_slots q,eventually_ge_atTop (1:ℝ),
    Spread.weighted_one (add_nonneg hb hb)
      (replaceCost_nonneg 1 (zero_le_one.trans hC) zero_le_one) (lt_min hγ hκ)
      (by decide : 1536+5 ≤ 3072) le_rfl] with n h₁ h₂ h₃ h₄ hn h₅
  intro t₀ ht₀ s v ho he hs X
  obtain ⟨hS,hπ⟩ := h₁ (v := v) ho he
  obtain ⟨⟨p⟩,hp⟩ := h₂ ht₀ ho he v.j v.inside (decision_time v)
  have hc := jump_charge_one hn hC ho p hS (h₄ (v := v) ho he hs hπ p)
  have hi := h₃ ht₀ ho he (full v) v.j le_rfl _ (at_decision v)
  have hw := (seg_weaken_spread hp hK (le_max_left K A) (min_le_left γ κ)).diff
    (seg_weaken_spread hi hA (le_max_right K A) (min_le_right γ κ))
  have hd := h₅ hw hc
  have hl := (full v).limited ho (le_refl v.j) (at_decision v)
  have he' : tiny n^1536 = (n⁻¹)^3 := by
    rw [← tiny_512 (zero_lt_one.trans_le hn),← pow_mul]
  rw [he'] at hd
  rw [heightAt,heightAt,track_field (full v) ho (le_refl v.j) (at_decision v),
    ← mul_sub,abs_mul,abs_of_pos (pos X)]
  exact (mul_le_mul_of_nonneg_left (Mean.change_le_range (supply P) X
    (one_limited (p.limited ho v.inside)) (one_limited hl)) (pos X).le).trans hd

end Critical.Shield.Alarm.OffBall.Source
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance segStoppedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {χ : UnitTorusMollifier} {J κ : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}



private theorem seg_force_bound {C : ℝ} (hC : 0 ≤ C) (hg : 0 < g) (hs : g ≤ 1)
    (ho : LowOrders a P j x g rates) :
    C * (loadAt (supply P) (courseField a j x) 2 x +
      (radiusTime x * loadAt (supply P) (courseField a j x) 1 x)^2) ≤
      C * (rates.L/2+1) * g^2 := by
  have he : g^(63/32:ℝ) ≤ g := by
    exact (Real.rpow_le_rpow_of_exponent_ge hg hs (by norm_num : (1:ℝ) ≤ 63/32)).trans_eq
      (Real.rpow_one _)
  rw [mul_assoc C,add_mul,one_mul,div_mul_eq_mul_div]
  have hn : 0 ≤ radiusTime x * loadAt (supply P) (courseField a j x) 1 x :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add ho.pair (pow_le_pow_left₀ hn (ho.first.trans he) 2)) hC


theorem segment_post_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W (segment φ χ t₀ ht₀) L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      |heightAt a P (j+1) X - heightAt a P j X| ≤ (N⁻¹)^3 := by
  filter_upwards [OffBall.Source.segment_outgoing_scalar W φ χ m L B hm] with N hn
  intro t₀ ht₀ a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  exact hn ht₀ (v := b) ho ha (hp j (Nat.lt_succ_self _)).safe

theorem segment_tie_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hm : m.Profiles) :
    ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ a : Course (Space Ω) m, a.i.length = n →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → Tie a P := by
  filter_upwards [segment_post_scalar W φ χ m (L+1) B hm,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (q.setup.loss.K+1)] with n hp hn hk
  intro t₀ ht₀ a ha hr j hj hs i hi t ht ht'
  subst n
  obtain ⟨hl,hu⟩ := jump_budget hr hn hk
  have hb : (j:ℝ)*(a.i.length⁻¹)^3 ≤ a.i.variance := by
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left a.i.variance_pos.le
        ((mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
          (sq_nonneg _)).trans hl))
  refine le_trans ?_ hb
  clear hb
  have hpos := a.i.length_pos
  induction j,hi using Nat.le_induction with
  | base => rw [sub_self,abs_zero]; positivity
  | succ j hij ih =>
    have hp' : priorSafe a P j := fun l hl => hs _ (hl.trans (Nat.lt_succ_self _))
    have h₀ : t = a.r.logPoint (j+1) :=
      le_antisymm (ht.2.trans (a.r.logPoint_mono (Nat.succ_le_succ hij))) ht'.1
    have hx : t ∈ a.r.arc j := h₀.symm ▸ a.r.arc_right j
    have hv := hp ht₀ a rfl hr.origin j hj hs
    dsimp only at hv
    have hv' : |heightAt a P (j+1) t - heightAt a P j t| ≤ (a.i.length⁻¹)^3 := by
      rwa [h₀]
    refine (abs_sub_le _ (heightAt a P j t) _).trans ((add_le_add hv'
      (ih (Nat.le_of_succ_le hj) hp' hx)).trans_eq ?_)
    push_cast
    ring

theorem segment_stopped (hm : m.Profiles) (hv : MovingProbes m)
    (h : SegmentPeelControl W φ χ q m L B J κ rates e) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := κ * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        Cap.Stopped a.r.logPoint (raw a P) j x (g^2) (radialPrice m P rates) (N⁻¹^2) := by
  obtain ⟨hC,hd⟩ := (arc_motion (m := m) (P := P)).choose_spec
  have hl := zero_le_one.trans rates.large
  have hc' : 0 ≤ radialPrice m P rates :=
    mul_nonneg hC (add_nonneg (div_nonneg hl (by norm_num)) zero_le_one)
  filter_upwards [coupling_small q,h 1 zero_lt_one,segment_post_scalar W φ χ m (L+1) B hm,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (q.setup.loss.K+1)] with N hu ho he hn hk
  intro t₀ ht₀ a ha hr g A j hj x hx hc hp
  subst N
  have hg : 0 < g := div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)
  obtain ⟨hs,hb⟩ := jump_budget hr hn hk
  have hpre {i} (hi : i ≤ j) : priorSafe a P i := fun l hl => hp l (hl.trans_le hi)
  refine ⟨sq_pos_of_pos hg,hc',sq_nonneg _,le_trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr hj) _) (sq_nonneg _)) hs,
    a.r.logPoint_mono,hx,?_,?_,?_⟩
  · intro l hl'
    change ContinuousOn (raw a P l) (a.r.arc l)
    rcases (hl'.trans hj).eq_or_lt with h'|h'
    · rw [h',a.r.last_arc]
      exact continuousOn_singleton _ _
    exact (hd hr.origin hv hu.1 h' (hpre hl')).1
  · intro l hl' t ht htx
    have hh : l < a.r.k := by
      refine (hl'.trans hj).lt_of_ne ?_
      intro heq
      rw [heq,Mesh.logPoint,Mesh.logPoint,min_self,min_eq_right (Nat.le_succ _)] at ht
      exact lt_irrefl _ (ht.1.trans ht.2)
    obtain ⟨h₁,h₂⟩ := (hd hr.origin hv hu.1 hh (hpre hl')).2 t ht
    have ht' : t ∈ a.r.arc l := Ioo_subset_Icc_self ht
    have h₃ := (ho ht₀ a rfl hr l hh.le t ht' (earlier hc hl' ht' htx) (hpre hl')).1
    exact ⟨h₁,h₂.trans (seg_force_bound hC hg (hu.2 _ hr.corridor) h₃)⟩
  · intro l hl'
    have hh := he ht₀ a rfl hr.origin l (hl'.trans_le hj) (hpre hl')
    dsimp only at hh
    rw [height_eq,height_eq,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at hh
    exact hh.trans hb

end MeanPath

end Critical.Shield.Method
