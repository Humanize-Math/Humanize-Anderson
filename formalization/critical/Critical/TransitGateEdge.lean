import Critical.TransitGateJump
import Critical.SpatialCharge

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitGateEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {s δ N n β L M : ℝ}


open MeanPath
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup} {B : ℝ}
  {a : Course (Space Ω) m}

private theorem origin_schedule (h : a.Origin W φ L B) :
    Reset.Schedule W a ⌊a.i.length⌋₊ a.i.length := by
  obtain ⟨N,i,c,x,G,hG,hn,r,_,h,_,_,_,rfl⟩ := h
  refine ⟨micro_bottom h.hl h.hb h.bottom h.high,h.low,h.high,hn,?_,
    Nat.floor_le i.length_pos.le,?_⟩
  · have hh : 0 < ⌊i.length⌋₊ := by exact_mod_cast hn
    change 1 ≤ (⌊i.length⌋₊:ℝ)
    exact_mod_cast (show 1 ≤ ⌊i.length⌋₊ from hh)
  · intro j z
    exact Sync.update hn (matrixHeat G hG)
      (Seed.sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)) W m r j z

theorem origin_paid (h : a.Origin W φ L B) (hs : priorSafe a P a.r.k) :
    Reset.Paid W a ⌊a.i.length⌋₊ a.r.k := by
  refine Reset.paid_of_safe hs ?_
  obtain ⟨N,i,c,x,G,hG,hn,r,_,h,_,_,hx,rfl⟩ := h
  intro j hj
  exact Reset.price_at r j hj h.hl h.hb h.high h.offset hx

private theorem left_lower (h : a.Origin W φ L B) {j : ℕ} (hj : j < a.r.k)
    (hn : Screen.Near a.a (10*q.setup.δ)) (ω : Space Ω) :
    Screen.Lower Screen.iso (Screen.form ((a.pre j).A ω)) (a.r.t (j+1)) (5*q.setup.δ) := by
  have ht := a.r.pos (j+1)
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  intro u
  rw [Screen.level,Screen.corr_iso ht,show 5*q.setup.δ = 10*q.setup.δ/2 by ring]
  exact hn.half hd (by linarith only [q.setup.small]) ht _ (h.preceding ω j hj ht le_rfl u)

private theorem depth_short (β : ℝ) (hp : 0 < β) :
    ∀ᶠ F : ℝ in atTop, ∀ {s : ℝ}, 0 < s → β*F/2 ≤ Reset.depth s →
      2*Real.pi*Real.sqrt s ≤ 1 := by
  filter_upwards [eventually_ge_atTop (4*Real.pi/β)] with F h
  intro t ht hh
  have hw := Real.sqrt_pos.mpr ht
  have hl : 2*Real.pi ≤ Reset.depth t :=
    by linarith only [hh,(div_le_iff₀ hp).mp h]
  rw [← le_div_iff₀ hw,one_div,← Real.exp_log hw,← Real.exp_neg]
  exact hl.trans (by unfold Reset.depth; linarith only [Real.add_one_le_exp (-Real.log (Real.sqrt t))])

private theorem one_edge (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∀ᶠ F : ℝ in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = F →
      a.Origin W φ L B → Screen.Near a.a (10*q.setup.δ) → priorSafe a P a.r.k →
      ∀ j < a.r.k, a.r.t (j+1) = a.finalTime →
      |faceRead (supply P) (a.pre j) a.finalTime -
        faceRead (supply P) (a.pre (j+1)) a.finalTime| ≤ Real.exp (-(β*F)/60)/32 := by
  have hd : 0 < 5*q.setup.δ := by have := q.setup.pos; positivity
  filter_upwards [gate_jump (supply P) hd q.beta q.short q.setup.nonneg,
    depth_short β q.beta] with F h hh
  intro a ha ho hn hs j hj he
  subst F
  have h₀ := origin_schedule ho
  let t := a.r.t (j+1)
  have ht : 0 < t := a.r.pos _
  have hu : t ≤ 1 := a.r.unit _ hj
  obtain ⟨hl,hh'⟩ := Reset.depth_range a.r h₀.bottom hj
  have hl' : β*a.i.length/2 ≤ Reset.depth t := by
    linarith only [hl,mul_le_mul_of_nonneg_left h₀.right q.beta.le]
  have hh'' : Reset.depth t ≤ 3*a.i.length :=
    hh'.trans (mul_le_mul_of_nonneg_left h₀.left (by norm_num))
  obtain ⟨G,hG,hb,_⟩ := ho.represent j
  rw [← he]
  refine h ht h₀.pos h₀.one h₀.short hl' hh'' hu (hh ht hl') (Reset.sheet W a ⌊a.i.length⌋₊ j)
    (origin_paid ho hs j hj) (a.pre j) (a.pre (j+1)) hG (congrArg Kinetic.D hb)
    (fun z => ho.prepared hj z (Real.sqrt_pos.mpr ht) ?_) ?_ ?_ ?_
  · rw [Real.sq_sqrt ht.le]
    exact a.r.increasing (Nat.le_succ _) hj
  · exact fun z => Alarm.stage _ _ ht hd (left_lower ho hj hn z)
  · have hh₁ : ∀ z, Screen.Lower Screen.iso (Screen.form ((a.pre (j+1)).A z))
        (a.r.t (j+1)) (5*q.setup.δ) := by
      intro z
      rcases (show j+1 ≤ a.r.k from hj).eq_or_lt with hfin|hfin
      · rw [hfin]
        exact end_lower ho (by omega) z hn (a.r.pos _) le_rfl
      have ha : a.r.t (j+2) = a.r.t (j+1) :=
        le_antisymm ((a.r.increasing hfin le_rfl).trans_eq he.symm)
          (a.r.increasing (Nat.le_succ _) hfin)
      have h := left_lower ho hfin hn z
      rwa [ha] at h
    exact fun z => Alarm.stage _ _ ht hd (hh₁ z)
  · intro z v
    exact (sub_eq_iff_eq_add'.mp (Spatial.single (Spatial.principal ho) h₀ z v j))

/-- At the final radius there may also be a repeated endpoint. Every
insertion between the earliest and latest reading is charged once. -/
theorem gate_edges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∀ᶠ F : ℝ in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = F →
      a.Origin W φ L B → Screen.Near a.a (10*q.setup.δ) → priorSafe a P a.r.k →
      ∀ {j : ℕ}, Face a (a.r.logPoint a.r.k) j →
      |faceRead (supply P) (a.pre j) a.finalTime - m.terminalRead P a| ≤ Real.exp (-(β*F)/60)/16 := by
  filter_upwards [one_edge W φ m L B] with F h
  intro a ha ho hn hs j hj
  rw [terminal_read_eq]
  have hf := hj.inside.2
  rcases hj.bound.eq_or_lt with he|hl
  · rw [he,sub_self,abs_zero]
    positivity
  have he : a.r.t (j+1) = a.finalTime := by
    have hh := hf.antisymm (a.r.log_terminal _)
    rw [Mesh.logPoint,Mesh.logPoint,min_self,min_eq_left hl] at hh
    exact (Real.sqrt_inj (a.r.pos _).le (a.r.pos _).le).mp
      (Real.log_injOn_pos (Real.sqrt_pos.mpr (a.r.pos _))
        (Real.sqrt_pos.mpr (a.r.pos _)) hh.symm)
  have hc := h ha ho hn hs j hl he
  rcases (show j+1 ≤ a.r.k from hl).eq_or_lt with hfin|hfin
  · rw [hfin] at hc
    exact hc.trans (by linarith only [Real.exp_pos (-(β*F)/60)])
  have he' : j+2 = a.r.k := by
    by_contra he'
    exact not_le.mpr (a.r.log_rise (j:=j+1) (by omega))
      ((a.r.log_terminal _).trans hf)
  have hb := h ha ho hn hs _ hfin (by rw [show j+1+1 = a.r.k from he']; rfl)
  rw [he'] at hb
  exact (abs_sub_le _ _ _).trans ((add_le_add hc hb).trans (by linarith only))

end Critical.Shield.Method

