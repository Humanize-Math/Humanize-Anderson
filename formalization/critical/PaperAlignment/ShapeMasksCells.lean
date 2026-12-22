import PaperAlignment.ShapeAlarmTape
import Critical.AlarmFluxFine
import Critical.AlarmFluxGrain
import Critical.AlarmFluxJumps

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart (segment)
local instance maskVaryFluxCell : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

variable {γ H S A L B β C : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s)


theorem segment_colored (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hs : 0 ≤ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {N ρ R σ : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {j : ℕ}, j < r.k → 1 ≤ i.length → 0 < ρ → ρ ≤ 1 → ρ ≤ R → r.t j ≤ ρ^2 → Scale i.length (ρ/R) σ →
      ∀ (F : Tape j → Test), Measurable (joint F) → Local F ρ H γ →
      Moments (supply P) (m.data W (segment φ χ tₛ htₛ) i r j) F ρ i.length S σ →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      Nonempty (Increment.Marked (supply P)
        (fun z => (ρ/R)^2*observed (supply P) (m.data W (segment φ χ tₛ htₛ) i r j) F ψ z)
        i.length (ρ/R) C 8) := by
  obtain ⟨D,hD,hm⟩ := weight_mass
  obtain ⟨K,hK,hlocal⟩ := local_normalized hγ hh ha
  have hsep := m.separation_pos (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B
  let U := 2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B
  have hU : 0 ≤ U := by unfold U; positivity
  let M := (8*(2*K+U)+3)^4
  obtain ⟨E₀,hE₀,hmom⟩ := normalized
  let C := 1 + D + M + E₀*A*S
  have h₀ : 0 ≤ M := by unfold M; positivity
  have hcost : 0 ≤ E₀*A*S := by positivity
  have hc : 1 ≤ C := by unfold C; linarith only [hD,h₀,
    hcost]
  refine ⟨C,hc,?_⟩
  intro tₛ htₛ N ρ R σ i r j hj hi hρ hu hle ht hσ F hf hloc hm' ψ hψ
  have hr := hρ.trans_le hle
  have hq : 0 < ρ/R := div_pos hρ hr
  obtain ⟨n,hn,h₁,h₂⟩ := grid_number hρ hu
  have hd : 0 ≤ m.padding (segment φ χ tₛ htₛ) i r j :=
    (mul_nonneg i.positive.le (segment φ χ tₛ htₛ).radius_nonneg).trans (le_max_left _ _)
  obtain ⟨b,hb₁,hb₂⟩ := palette (q := ρ/R) hn hρ h₁ hK hU hd
    (margin_bound m i r hl hb hj hρ ht)
  let Y := m.data W (segment φ χ tₛ htₛ) i r j
  have hy : Measurable Y := m.data_measurable W (segment φ χ tₛ htₛ) i r j
  have hwt := (hm hn hρ hr hle h₁ h₂).trans
    (by unfold C; linarith only [h₀,hcost] : D ≤ C)
  have hc' : M ≤ C := by unfold C; linarith only [hD,hcost]
  have hc'' : E₀*A*S ≤ C := by unfold C; linarith only [hD,h₀]
  have hcount := hb₂.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hp := hmom hn hρ hr hle h₂ ha hs hσ.1.le hi hy hf hm' ψ hψ
  let f := cell ρ R F ψ (n := n)
  obtain ⟨c,G,hG,hmG,he,hloc',hmG'⟩ :=
    local_cells W (segment φ χ tₛ htₛ) m i r hj hn (by unfold OffBall.reading; positivity : 0 < OffBall.reading K (ρ/R) ρ)
      hb₁ f (measurable_cell hf _ _ _) (fun u p => (hp u p).1)
      (hlocal hn hρ hr hle h₂ hloc ψ hψ)
  refine assemble hq ((div_le_one hr).mpr hle) hc hi hσ c hcount
    (cellWeight R) (OffBall.weight_pos R) (weight_small R) hwt
    (fun u z => f u (Y z)) G hG hmG he hloc' ?_ _
    (decompose hn hρ hr hy hf ψ (fun u => (hp u 1).1))
  intro u p
  have he' := bound hi hσ.1.le p
  exact ⟨(hmG' u p).1,(hmG' u p).2.trans ((hp u p).2.trans
    (pow_le_pow_left₀ (mul_nonneg hcost he') (mul_le_mul_of_nonneg_right hc'' he') p))⟩

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart (segment)
local instance maskVaryFluxGrain : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

  {T : ℝ}

theorem segment_coarse (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (u : v.Retained) (d : Scan.Probe v.radius T), (Base.grain u).a ≤ d.stop →
      Nonempty (Increment.Marked (supply P)
        (reading (full v) d u.k (Base.grain u).a) v.p.i.length
        (Real.exp (Base.grain u).a/v.radius) C 8) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ χ m h
    (by norm_num : (0:ℝ)<1/8) (1/8)
  obtain ⟨C,hC,hc⟩ := Mark.segment_colored W φ χ m hl hb hb' hH htest
    (by unfold loss; positivity : 0 ≤ H*loss b)
  refine ⟨C,max N₁ 1,hC,?_⟩
  intro tₛ htₛ s v ho hlen u d hs
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  let x := (Base.grain u).a
  have hw := Real.exp_pos x
  have hj : u.k < v.p.r.k := u.prior.trans_lt v.inside
  obtain ⟨ht₀,ht₁⟩ := (full v).interval (Base.grain u).inside
  have he : Real.exp x = v.p.i.length^(-20:ℝ)*v.radius := by
    change Real.exp (Real.log (Real.sqrt v.cut)) = _
    rw [Real.exp_log (Real.sqrt_pos.mpr v.positive),Visit.cut,
      Real.sqrt_sq (mul_nonneg (Real.rpow_pos_of_pos v.p.i.length_pos _).le (Real.sqrt_nonneg _))]
    rfl
  have hq : Real.exp x/v.radius = v.p.i.length^(-20:ℝ) := by
    rw [he,mul_div_cancel_right₀ _ v.radius_pos.ne']
  have hu : Real.exp x ≤ 1 := le_of_sq_le_sq (by
    rw [one_pow]; exact ht₁.trans (v.p.r.unit _ hj)) zero_le_one
  have hr : Real.exp x ≤ v.radius := by
    rw [he]
    exact mul_le_of_le_one_left v.radius_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have hσ : Scale v.p.i.length (Real.exp x/v.radius) 1 := by
    rw [hq]
    exact coarse_scale hn
  obtain ⟨F,hF,hlocal,heq⟩ := htape htₛ ho hn₁ (full v) u.k u.prior x
    (Base.grain u).inside (Force.eighth x)
    (by unfold radiusTime; linarith) (by unfold radiusTime; linarith)
    (by unfold radiusTime; nlinarith only [hu,hw])
  have hm := coarse_moments (P := P) hw hb' hH hn hF hlocal
    (m.data_measurable W (segment φ χ tₛ htₛ) v.p.i v.p.r u.k)
  have hp := d.left x hs
  unfold reading
  rw [← placed d _ hs]
  change Nonempty (Increment.Marked _ (fun z => (Real.exp x/v.radius)^2 * observed (supply P) id
    (fun z => sample (Force.eighth x) (full v) u.k x z) _ z) _ _ _ _)
  rw [heq]
  generalize hp' : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',r,_,_,_,_,_,rfl⟩ := ho
  exact hc htₛ i r hj hn hw hu hr ht₀ hσ F hF hlocal hm _ hp

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart (segment)
local instance maskVaryFluxFine : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

  {T A : ℝ}

theorem segment_fine (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hA : 0 ≤ A) (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W (segment φ χ tₛ htₛ) L B c → N₀ ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ A →
      ∀ hu : v.site.microscopic, Entry (Base.micro hu) T C := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.segment_defect_tape (L := L) (B := B) W φ χ m h
  obtain ⟨D,N₂,hD,hM⟩ := Mark.segment_defect_moments (L := L) W φ χ m hA hb
  obtain ⟨C,hC,hc⟩ := Mark.segment_colored W φ χ m hl hb hb' hH htest hD
  refine ⟨C,max N₁ (max N₂ 1),hC,?_⟩
  intro tₛ htₛ s v c ho hlen hs hm hu d hd
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  let x := Boot.start v
  have hw := Real.exp_pos x
  have he : Real.exp x ≤ 1 := (Boot.start_small ho).1.trans v.p.i.small.le
  have hi : 0 < v.p.r.k := (Nat.zero_le _).trans_lt v.inside
  have hr : Real.exp x ≤ v.radius := by
    refine le_of_sq_le_sq ?_ v.radius_pos.le
    rw [show (Real.exp x)^2 = _ from Boot.start_sq v,Visit.radius,
      Real.sq_sqrt (show 0 ≤ v.time from (v.p.r.pos _).le),← v.p.r.start]
    exact v.p.r.increasing (Nat.zero_le _) v.inside
  have ht := ((full v).interval (Boot.start_region v)).1
  obtain ⟨F,hF,hlocal,heq⟩ := htape htₛ ho.origin hn₁
  have hvar := hM htₛ ho hn₂ hs hm F hF heq
  have hp := d.left x hd
  change Nonempty (Increment.Marked (supply P) (reading (full v) d 0 x) v.p.i.length
    (Real.exp x/v.radius) C 8)
  rw [← defect_probe ho.origin d hd,heq]
  generalize hp' : v.p = p at *
  obtain ⟨N,i,ξ,G,hG,hn',r,_,_,_,_,_,rfl⟩ := ho
  exact hc htₛ i r hi hn₃ hw he hr ht (ordinary hn₃ _) F hF hlocal hvar _ hp

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart (segment)
local instance maskVaryFluxJumps : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {T : ℝ}

theorem segment_jumps (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j < r.k →
      ∀ {R : ℝ}, crossRadius v.p.r j ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Increment.Marked (supply P) (pulse r j R ψ) v.p.i.length (crossRadius v.p.r j/R) C 8) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.segment_tape_changes (L := L) (B := B) W φ χ m h
  obtain ⟨A,hA,hM⟩ := Mark.jump_moments q
  obtain ⟨C,hC,hc⟩ := Mark.segment_colored W φ χ m hl hb hb' hH htest hA
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 (hM.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨C,max N₁ (max N₂ (2*N₃)),hC,?_⟩
  intro tₛ htₛ s v ho hlen r j hj R hr ψ hψ
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hm',hlen'⟩ := hm _ hn₂
  have hj' := (hj.trans_le r.prior).trans v.inside
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ hj'
  have hw : 0 < crossRadius v.p.r j := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hu : crossRadius v.p.r j ≤ 1 := Real.sqrt_le_one.mpr (v.p.r.unit _ hj')
  have ht : v.p.r.t (j+1) ≤ (crossRadius v.p.r j)^2 := (Real.sq_sqrt (v.p.r.pos _).le).ge
  obtain ⟨F,hF,hlocal,he⟩ := htape htₛ ho hn₁ r j hj
  have hvar := hm' r ho rfl hj hπ
  rw [he] at hvar
  unfold pulse
  rw [he]
  have hi := lt_of_le_of_lt (hj.trans_le r.prior) v.inside
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc htₛ i u hi hlen' hw hu hr ht (ordinary hlen' _) F hF hlocal hvar ψ hψ


end Critical.Shield.Alarm.OffBall.Source.Mark
end
