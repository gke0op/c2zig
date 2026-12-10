const std = @import("std");
const Allocator=std.mem.Allocator;const Ast=std.zig.Ast;
const audit = @import("../audit.zig");
fn strLess(_:void,a:[]const u8,b:[]const u8) bool {return std.mem.lessThan(u8,a,b);}pub const Span=struct{start:usize,end:usize};pub const SpanEdit=struct {start:usize,end:usize,replacement:[]const u8,rule_id:RuleId,};fn z263(_:void,a:SpanEdit,b:SpanEdit) bool {if (a.start!=b.start) return a.start < b.start;return a.end > b.end;}pub const RuleId=enum(u8) {FB1_narrow_uint_subscript_for=0,FB2_usize_braceless_scoped_ansi_c_for=1,FA5_bool_roundtrip_and_macro_peel=2,FA1_exact_same_type_as_peel=3,FA2_nested_dup_and_lit_wrapper_peel=4,FA3_vardecl_promote_and_exact_sink_peel=5,FA4_dest_inferred_cast_and_shift_peel=6,FA6_peer_anchored_lit_and_narrow_cmp_peel=7,pub const COUNT:usize=8;pub fn name(self:RuleId) []const u8 {return switch (self) {
.FB1_narrow_uint_subscript_for => "FB1_narrow_uint_subscript_for", .FB2_usize_braceless_scoped_ansi_c_for => "FB2_usize_braceless_scoped_ansi_c_for", .FA5_bool_roundtrip_and_macro_peel => "FA5_bool_roundtrip_and_macro_peel", .FA1_exact_same_type_as_peel => "FA1_exact_same_type_as_peel", .FA2_nested_dup_and_lit_wrapper_peel => "FA2_nested_dup_and_lit_wrapper_peel", .FA3_vardecl_promote_and_exact_sink_peel => "FA3_vardecl_promote_and_exact_sink_peel", .FA4_dest_inferred_cast_and_shift_peel => "FA4_dest_inferred_cast_and_shift_peel", .FA6_peer_anchored_lit_and_narrow_cmp_peel => "FA6_peer_anchored_lit_and_narrow_cmp_peel", }; } };
pub const RuleMask=struct {enabled:[RuleId.COUNT]bool=@splat(true),pub fn only(r:RuleId) RuleMask {var m=RuleMask{ .enabled=@splat(false)};m.enabled[@intFromEnum(r)]=true;return m;}pub fn has(self:RuleMask,r:RuleId) bool {return self.enabled[@intFromEnum(r)];}};pub const RuleStats=struct {sites_applied:[RuleId.COUNT]usize=@splat(0),fb1_subscript_cast_saves_n04:usize=0,fb1_subscript_cast_saves_n03:usize=0,fa1_ident_sites:usize=0,fa1_expr_sites:usize=0,fa3_vardecl_promote_sites:usize=0,fa3_typed_sink_sites:usize=0,fa4_intcast_sink_sites:usize=0,fa4_truncate_sink_sites:usize=0,fa4_bitcast_sink_sites:usize=0,fa4_shift_lit_sites:usize=0,fa4_identity_intcast_sites:usize=0,fa22_align_const_ptr_sites:usize=0,fa5_eq_ne_zero_bool_sites:usize=0,fa5_int_bool_wrapper_sites:usize=0,fa6_peer_lit_sites:usize=0,fa6_narrow_cmp_sites:usize=0,pub fn add(self:*RuleStats,o:RuleStats) void {for (0..RuleId.COUNT) |i| self.sites_applied[i] += o.sites_applied[i];self.fb1_subscript_cast_saves_n04 += o.fb1_subscript_cast_saves_n04;self.fb1_subscript_cast_saves_n03 += o.fb1_subscript_cast_saves_n03;self.fa1_ident_sites += o.fa1_ident_sites;self.fa1_expr_sites += o.fa1_expr_sites;
self.fa3_vardecl_promote_sites += o.fa3_vardecl_promote_sites;self.fa3_typed_sink_sites += o.fa3_typed_sink_sites;self.fa4_intcast_sink_sites += o.fa4_intcast_sink_sites;self.fa4_truncate_sink_sites += o.fa4_truncate_sink_sites;self.fa4_bitcast_sink_sites += o.fa4_bitcast_sink_sites;self.fa4_shift_lit_sites += o.fa4_shift_lit_sites;self.fa4_identity_intcast_sites += o.fa4_identity_intcast_sites;self.fa22_align_const_ptr_sites += o.fa22_align_const_ptr_sites;self.fa5_eq_ne_zero_bool_sites += o.fa5_eq_ne_zero_bool_sites;self.fa5_int_bool_wrapper_sites += o.fa5_int_bool_wrapper_sites;self.fa6_peer_lit_sites += o.fa6_peer_lit_sites;self.fa6_narrow_cmp_sites += o.fa6_narrow_cmp_sites;}};fn nodeSpan(tree:*const Ast,node:Ast.Node.Index) Span {const f=tree.firstToken(node);const l=tree.lastToken(node);return .{.start=tree.tokenStart(f),.end=tree.tokenStart(l) + tree.tokenSlice(l).len,};}fn z272(tree:*const Ast,tok:Ast.TokenIndex) Span {const s=tree.tokenStart(tok);return .{ .start=s,.end=s + tree.tokenSlice(tok).len};}fn unwrapGrouped(tree:*const Ast,start_node:Ast.Node.Index) Ast.Node.Index {var cur=start_node;while (tree.nodeTag(cur)==.grouped_expression) {
cur=tree.nodeData(cur).node_and_token[0];}return cur;}fn trimSrc(tree:*const Ast,node:Ast.Node.Index) []const u8 {
return std.mem.trim(u8, tree.getNodeSource(node), " \t\r\n"); }
fn z258(expr_s:[]const u8) []const u8 {
const s = std.mem.trim(u8, expr_s, " \t\r\n()");
var end:usize=0;
while (end < s.len and (std.ascii.isAlphanumeric(s[end]) or s[end] == '_')) : (end += 1) {}
return if (end > 0) s[0..end] else s;}fn z65(tree:*const Ast,n:Ast.Node.Index,a_s:[]const u8,b_s:[]const u8,a_root:[]const u8,b_root:[]const u8) bool {const s=trimSrc(tree,unwrapGrouped(tree,n));if (std.mem.eql(u8,s,a_s) or std.mem.eql(u8,s,b_s)) return true;const f_tok=tree.firstToken(n);const l_tok=tree.lastToken(n);var ti=f_tok;while (ti<=l_tok) :(ti += 1) {if (tree.tokenTag(ti)==.identifier) {const id_s=tree.tokenSlice(ti);if (std.mem.eql(u8,id_s,a_s) or std.mem.eql(u8,id_s,b_s) or
(a_root.len > 0 and std.mem.eql(u8,id_s,a_root)) or
(b_root.len > 0 and std.mem.eql(u8,id_s,b_root))) {return true;}}}return false;}fn z104(tree:*const Ast,ident:[]const u8) bool {if (ident.len==0) return false;for (1..tree.nodes.len) |idx| {const n:Ast.Node.Index=@enumFromInt(idx);if (tree.nodeTag(n)==.address_of) {const sub=tree.nodeData(n).node;if (z65(tree,sub,ident,ident,ident,ident)) return true;}}return false;}fn z146(sem:*const SemanticIndex,op_n:Ast.Node.Index,op_s:[]const u8) bool {const tree=sem.tree;const u=unwrapGrouped(tree,op_n);if (tree.nodeTag(u)!=.identifier) return false;const ri=sem.resolveIdent(tree.firstToken(u),op_s) orelse return false;if (ri.shadowed or ri.decl.is_global_or_container) return false;if (ri.is_param) return !z104(tree,op_s);return ri.decl.is_const and !z104(tree,op_s);}fn z97(sem:*const SemanticIndex,branch_n:Ast.Node.Index,use_n:Ast.Node.Index,oa:Ast.Node.Index,ob:Ast.Node.Index,a_s:[]const u8,b_s:[]const u8) bool {const tree=sem.tree;const br_first=tree.firstToken(branch_n);const use_first=tree.firstToken(use_n);if (use_first<=br_first) return false;const a_root=z258(a_s);const b_root=z258(b_s);const both_immutable=z146(sem,oa,a_s) and z146(sem,ob,b_s);for (1..tree.nodes.len) |idx| {
const n:Ast.Node.Index=@enumFromInt(idx);const nf=tree.firstToken(n);const nl=tree.lastToken(n);if (nf < br_first or nf>=use_first) continue;switch (tree.nodeTag(n)) {.assign,.assign_mul,.assign_div,.assign_mod,.assign_add,.assign_sub,.assign_shl,.assign_shl_sat,.assign_shr,.assign_bit_and,.assign_bit_or,.assign_bit_xor,.assign_add_wrap,.assign_sub_wrap,.assign_mul_wrap,.assign_add_sat,.assign_sub_sat,.assign_mul_sat,=> {const lhs,_=tree.nodeData(n).node_and_node;const lhs_u=unwrapGrouped(tree,lhs);if (z65(tree,lhs_u,a_s,b_s,a_root,b_root) or tree.nodeTag(lhs_u)==.deref) {return true;}if (!both_immutable and tree.nodeTag(lhs_u)!=.identifier) {return true;}},.call,.call_comma,.call_one,.call_one_comma=>{if (!both_immutable) return true;},.assign_destructure=>return true,.address_of=>{const sub=tree.nodeData(n).node;if (z65(tree,sub,a_s,b_s,a_root,b_root)) {return true;}},.local_var_decl,.simple_var_decl,.aligned_var_decl,.global_var_decl=>{if (tree.fullVarDecl(n)) |vd| {const vname=tree.tokenSlice(vd.ast.mut_token + 1);if (std.mem.eql(u8,vname,a_s) or std.mem.eql(u8,vname,b_s) or
std.mem.eql(u8,vname,a_root) or std.mem.eql(u8,vname,b_root)) {return true;}}
}, .@"while", .while_simple, .while_cont, .@"for", .for_simple => {
if (nl>=use_first) return true;},else=>{},}}return false;}fn z116(tree:*const Ast,node:Ast.Node.Index) bool {return switch (tree.nodeTag(node)) {.identifier,.number_literal,.char_literal,.string_literal,.enum_literal,.field_access,.call_one,.call_one_comma,.call,.call_comma,.builtin_call_two,.builtin_call_two_comma,.builtin_call,.builtin_call_comma,.grouped_expression,.array_access,.unwrap_optional,.deref,=> true,else=>false,};}fn safeExprStr(alloc:Allocator,tree:*const Ast,node:Ast.Node.Index) ![]const u8 {if (z116(tree,node)) return trimSrc(tree,node);
return std.fmt.allocPrint(alloc, "({s})", .{trimSrc(tree, node)}); }
const BuiltinCallView=struct{name:[]const u8,params:[]const Ast.Node.Index};fn z283(tree:*const Ast,buf:*[2]Ast.Node.Index,node:Ast.Node.Index) ?BuiltinCallView {const params=tree.*.builtinCallParams(buf,node) orelse return null;const tok=tree.nodeMainToken(node);return .{ .name=tree.*.tokenSlice(tok),.params=params};}const NodeSpanItem=struct{node:u32,first_tok:u32,last_tok:u32};fn z264(_:void,a:NodeSpanItem,b:NodeSpanItem) bool {if (a.first_tok!=b.first_tok) return a.first_tok < b.first_tok;if (a.last_tok!=b.last_tok) return a.last_tok > b.last_tok;return a.node < b.node;}fn z12(alloc:Allocator,tree:*const Ast) ![]u32 {const n_nodes=tree.nodes.len;const parents=try alloc.alloc(u32,n_nodes);@memset(parents,0);if (n_nodes<=1) return parents;var items=try alloc.alloc(NodeSpanItem,n_nodes - 1);var idx:u32=1;while (idx < n_nodes) :(idx += 1) {const ni:Ast.Node.Index=@enumFromInt(idx);items[idx - 1]=.{ .node=idx,.first_tok=tree.firstToken(ni),.last_tok=tree.lastToken(ni)};}std.mem.sort(NodeSpanItem,items,{},z264);var stack:std.ArrayListUnmanaged(NodeSpanItem)=.empty;for (items) |it| {while (stack.items.len > 0) {const top=stack.items[stack.items.len - 1];
if (it.first_tok>=top.first_tok and it.last_tok<=top.last_tok) {parents[it.node]=top.node;break;}_=stack.pop();}try stack.append(alloc,it);}return parents;}const LocalDeclInfo=struct {decl_node:u32,name:[]const u8,ty_str:[]const u8,init_str:[]const u8,init_node:u32=0,is_for_elem_capture:bool=false,is_if_opt_capture:bool=false,is_const:bool,is_global_or_container:bool,scope_first_tok:u32,scope_last_tok:u32,decl_first_tok:u32,decl_last_tok:u32,};const FnScopeInfo=struct {fn_node:u32,qual_name:[]const u8,short_name:[]const u8,ret_ty_str:[]const u8,payload_ret_ty:[]const u8,is_generic:bool,body_first_tok:u32,body_last_tok:u32,params:[]const LocalDeclInfo,};const StructFieldKey=struct {struct_name:[]const u8,field_name:[]const u8,};const SemanticIndex=struct {tree:*const Ast,parents:[]const u32,fn_scopes:[]const FnScopeInfo,local_decls:[]const LocalDeclInfo,type_aliases:std.StringHashMapUnmanaged([]const u8),
struct_types: std.StringHashMapUnmanaged(void), // "StructName" -> void
struct_fields: std.StringHashMapUnmanaged([]const u8), // "StructName.field" -> ty_str
container_decls: std.StringHashMapUnmanaged([]const u8), // "StructName.const_or_var" -> ty_str
container_var_decls: std.StringHashMapUnmanaged(bool), // "StructName.var" -> true when keyword_var
unique_fns: std.StringHashMapUnmanaged(?FnScopeInfo), // short_name -> unique FnScopeInfo (null if ambiguous)
qual_fns: std.StringHashMapUnmanaged(FnScopeInfo), // "StructName.fnName" -> FnScopeInfo
quoted_true_zero_one: ?bool, // true if @"true" == 1
quoted_false_zero_one: ?bool, // false if @"false" == 0
fn canonType(self:*const SemanticIndex,raw_ty:[]const u8) []const u8 {
var cur = std.mem.trim(u8, raw_ty, " \t\r\n");
var steps:usize=0;while (steps < 4) :(steps += 1) {if (self.type_aliases.get(cur)) |aliased| {if (aliased.len==0) break;cur=aliased;} else break;}return cur;}fn enclosingFn(self:*const SemanticIndex,tok:u32) ?FnScopeInfo {var best:?FnScopeInfo=null;for (self.fn_scopes) |fs| {if (tok>=fs.body_first_tok and tok<=fs.body_last_tok) {if (best==null or (fs.body_last_tok - fs.body_first_tok) < (best.?.body_last_tok - best.?.body_first_tok)) {best=fs;}}}return best;}fn resolveIdent(self:*const SemanticIndex,use_tok:u32,ident:[]const u8) ?struct {decl:LocalDeclInfo,is_param:bool,shadowed:bool,} {const bf=self.enclosingFn(use_tok);var matches:usize=0;var chosen:?LocalDeclInfo=null;for (self.local_decls) |ld| {if (ld.is_global_or_container) continue;if (!std.mem.eql(u8,ld.name,ident)) continue;if (use_tok > ld.decl_last_tok and use_tok>=ld.scope_first_tok and use_tok<=ld.scope_last_tok) {if (bf) |f| {if (ld.scope_first_tok>=f.body_first_tok) {matches += 1;if (chosen==null or ld.decl_first_tok > chosen.?.decl_first_tok) {chosen=ld;}}}}}var param_hit:?LocalDeclInfo=null;if (bf) |f| {for (f.params) |pm| {if (std.mem.eql(u8,pm.name,ident)) {param_hit=pm;matches += 1;}}}if (chosen) |c| {
return .{ .decl=c,.is_param=false,.shadowed=matches > 1};}if (param_hit) |pm| {return .{ .decl=pm,.is_param=true,.shadowed=matches > 1};}var global_matches:usize=0;var global_chosen:?LocalDeclInfo=null;for (self.local_decls) |ld| {if (!ld.is_global_or_container) continue;if (!std.mem.eql(u8,ld.name,ident)) continue;if (use_tok>=ld.scope_first_tok and use_tok<=ld.scope_last_tok) {global_matches += 1;global_chosen=ld;}}if (global_matches==1) {if (global_chosen) |gc| {if (gc.is_const or gc.ty_str.len > 0) {return .{ .decl=gc,.is_param=false,.shadowed=false};}}}return null;}fn hasOuterActiveIdent(self:*const SemanticIndex,loop_tok:u32,ident:[]const u8,ignore_decl_node:u32) bool {if (self.enclosingFn(loop_tok)) |f| {for (f.params) |pm| {if (std.mem.eql(u8,pm.name,ident)) return true;}}for (self.local_decls) |ld| {if (ld.decl_node==ignore_decl_node) continue;if (!std.mem.eql(u8,ld.name,ident)) continue;if (loop_tok>=ld.scope_first_tok and loop_tok<=ld.scope_last_tok and ld.decl_first_tok < loop_tok) {return true;}}return false;}};fn z270(ret_s:[]const u8) []const u8 {
if (std.mem.indexOfScalar(u8, ret_s, '!')) |bang| {
return std.mem.trim(u8, ret_s[bang + 1 ..], " \t\r\n"); }
return ret_s;}fn isConcretePrimitiveType(ty:[]const u8) bool {
if (std.mem.eql(u8, ty, "usize") or std.mem.eql(u8, ty, "isize") or std.mem.eql(u8, ty, "bool") or
std.mem.eql(u8, ty, "f16") or std.mem.eql(u8, ty, "f32") or std.mem.eql(u8, ty, "f64") or
std.mem.eql(u8, ty, "f80") or std.mem.eql(u8, ty, "f128")) return true;
if (ty.len >= 2 and (ty[0] == 'u' or ty[0] == 'i')) {
for (ty[1..]) |c| {
if (c < '0' or c > '9') return false; }
return true;}return false;}fn isAnyIntType(ty:[]const u8) bool {
if (std.mem.eql(u8, ty, "usize") or std.mem.eql(u8, ty, "isize")) return true;
if (ty.len >= 2 and (ty[0] == 'u' or ty[0] == 'i')) {
for (ty[1..]) |c| if (c < '0' or c > '9') return false;
const bits=std.fmt.parseInt(u32,ty[1..],10) catch return false;
if (ty[0] == 'u') return bits >= 1;
return bits>=2;}return false;}fn isUnsignedIntAtLeast2(ty:[]const u8) bool {
if (std.mem.eql(u8, ty, "usize")) return true;
if (ty.len >= 2 and ty[0] == 'u') {
const bits=std.fmt.parseInt(u32,ty[1..],10) catch return false;return bits>=2;}return false;}fn isFloatType(ty:[]const u8) bool {
return std.mem.eql(u8, ty, "f16") or std.mem.eql(u8, ty, "f32") or std.mem.eql(u8, ty, "f64") or
std.mem.eql(u8, ty, "f80") or std.mem.eql(u8, ty, "f128"); }
fn z242(ty:[]const u8) ?u32 {
if (std.mem.eql(u8, ty, "usize") or std.mem.eql(u8, ty, "isize")) return 32; // Safe on both ILP32 and LP64!
if (ty.len >= 2 and (ty[0] == 'u' or ty[0] == 'i')) {
return std.fmt.parseInt(u32,ty[1..],10) catch null;}return null;}fn maxValueOfNarrowInt(ty:[]const u8) ?u128 {
if (ty.len >= 2 and ty[0] == 'u') {
const bits=std.fmt.parseInt(u8,ty[1..],10) catch return null;if (bits==0 or bits > 64) return null;if (bits==64) return std.math.maxInt(u64);return (@as(u128,1) << @intCast(bits)) - 1;}
if (ty.len >= 2 and ty[0] == 'i') {
const bits=std.fmt.parseInt(u8,ty[1..],10) catch return null;if (bits < 2 or bits > 64) return null;return (@as(u128,1) << @intCast(bits - 1)) - 1;}return null;}fn isStrictValueSubtype(narrow:[]const u8,wide:[]const u8) bool {if (std.mem.eql(u8,narrow,wide)) return false;
if (std.mem.eql(u8, narrow, "usize")) {
return std.mem.eql(u8, wide, "u64") or std.mem.eql(u8, wide, "u128") or std.mem.eql(u8, wide, "i128"); }
if (narrow.len >= 2 and narrow[0] == 'u') {
const n_bits=std.fmt.parseInt(u32,narrow[1..],10) catch return false;if (n_bits < 1 or n_bits > 64) return false;
if (std.mem.eql(u8, wide, "usize")) return n_bits <= 32;
if (std.mem.eql(u8, wide, "isize")) return n_bits < 32;
if (wide.len >= 2 and (wide[0] == 'u' or wide[0] == 'i')) {
const w_bits=std.fmt.parseInt(u32,wide[1..],10) catch return false;return n_bits < w_bits;}return false;}
if (narrow.len >= 2 and narrow[0] == 'i') {
const n_bits=std.fmt.parseInt(u32,narrow[1..],10) catch return false;if (n_bits < 2 or n_bits > 64) return false;
if (std.mem.eql(u8, wide, "isize")) return n_bits <= 32;
if (wide.len >= 2 and wide[0] == 'i') {
const w_bits=std.fmt.parseInt(u32,wide[1..],10) catch return false;return n_bits < w_bits;}return false;}return false;}fn z210(narrow:[]const u8,wide:[]const u8) bool {
if (std.mem.eql(u8, narrow, "f16")) return std.mem.eql(u8, wide, "f32") or std.mem.eql(u8, wide, "f64") or std.mem.eql(u8, wide, "f80") or std.mem.eql(u8, wide, "f128");
if (std.mem.eql(u8, narrow, "f32")) return std.mem.eql(u8, wide, "f64") or std.mem.eql(u8, wide, "f80") or std.mem.eql(u8, wide, "f128");
if (std.mem.eql(u8, narrow, "f64")) return std.mem.eql(u8, wide, "f80") or std.mem.eql(u8, wide, "f128");
if (std.mem.eql(u8, narrow, "f80")) return std.mem.eql(u8, wide, "f128");
return false;}fn parseNonNegIntOrCharLit(raw:[]const u8) ?u128 {
const s = std.mem.trim(u8, raw, " \t\r\n");
if (s.len==0) return null;
if (s.len >= 3 and s[0] == '\'' and s[s.len - 1] == '\'') {
const inner=s[1 .. s.len - 1];
if (inner.len == 1 and inner[0] != '\\') return @as(u128, inner[0]);
if (std.mem.eql(u8, inner, "\\n")) return 10;
if (std.mem.eql(u8, inner, "\\r")) return 13;
if (std.mem.eql(u8, inner, "\\t")) return 9;
if (std.mem.eql(u8, inner, "\\\\")) return '\\';
if (std.mem.eql(u8, inner, "\\'")) return '\'';
if (std.mem.eql(u8, inner, "\\\"")) return '"';
if (std.mem.eql(u8, inner, "\\0")) return 0;
if (inner.len == 4 and std.mem.startsWith(u8, inner, "\\x")) {
return std.fmt.parseInt(u128,inner[2..],16) catch null;}return null;}
if (std.mem.indexOfScalar(u8, s, '.') != null) return null;
if ((std.mem.startsWith(u8, s, "0x") or std.mem.startsWith(u8, s, "0X")) and std.mem.indexOfAny(u8, s, "pP") != null) return null;
if (!std.mem.startsWith(u8, s, "0x") and !std.mem.startsWith(u8, s, "0X") and std.mem.indexOfAny(u8, s, "eE") != null) return null;
return std.fmt.parseInt(u128,s,0) catch null;}fn z254(sem:*const SemanticIndex,raw_node:Ast.Node.Index,require_container:bool) ?struct {val:u128,ty_str:[]const u8,ident_str:[]const u8,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (tree.nodeTag(u)!=.identifier) return null;const id_s=tree.getNodeSource(u);const ri=sem.resolveIdent(tree.firstToken(u),id_s) orelse return null;if (ri.shadowed or ri.is_param or !ri.decl.is_const) return null;if (require_container and !ri.decl.is_global_or_container) return null;const c_ty=sem.canonType(ri.decl.ty_str);if (c_ty.len==0 or !isAnyIntType(c_ty)) return null;const lv=parseNonNegIntOrCharLit(ri.decl.init_str) orelse return null;return .{ .val=lv,.ty_str=c_ty,.ident_str=id_s};}const ConstNonNegEval=struct {val:u128,has_container_const:bool,has_shl_as_peel:bool,};fn z54(sem:*const SemanticIndex,raw_node:Ast.Node.Index,depth:usize) ?ConstNonNegEval {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (isNonNegLitNode(tree,u)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,u)) orelse return null;if (lv > std.math.maxInt(i32)) return null;
return .{ .val=lv,.has_container_const=false,.has_shl_as_peel=false};}if (z254(sem,u,true)) |ci| {if (ci.val > std.math.maxInt(i32)) return null;return .{ .val=ci.val,.has_container_const=true,.has_shl_as_peel=false};}const tag=tree.nodeTag(u);if (tag==.add or tag==.sub or tag==.mul) {const lhs,const rhs=tree.nodeData(u).node_and_node;const l=z54(sem,lhs,depth + 1) orelse return null;const r=z54(sem,rhs,depth + 1) orelse return null;const v:u128=switch (tag) {.add=>l.val + r.val,.sub=>if (l.val>=r.val) l.val - r.val else return null,.mul=>l.val * r.val,else=>unreachable,};if (v > std.math.maxInt(i32)) return null;return .{.val=v,.has_container_const=l.has_container_const or r.has_container_const,.has_shl_as_peel=l.has_shl_as_peel or r.has_shl_as_peel,};}if (tag==.shl) {const lhs,const rhs=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,lhs);const ru=unwrapGrouped(tree,rhs);if (isNonNegLitNode(tree,ru)) {const rv=parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse return null;if (rv < 31) {var b_sl:[2]Ast.Node.Index=undefined;if (z283(tree,&b_sl,lu)) |bc_sl| {
if (std.mem.eql(u8, bc_sl.name, "@as") and bc_sl.params.len == 2 and std.mem.eql(u8, sem.canonType(trimSrc(tree, bc_sl.params[0])), "i32")) {
const in_l=unwrapGrouped(tree,bc_sl.params[1]);if (isNonNegLitNode(tree,in_l)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,in_l)) orelse return null;const sh_amt:u7=@intCast(rv);const v=lv << sh_amt;if (v<=std.math.maxInt(i32)) {return .{ .val=v,.has_container_const=false,.has_shl_as_peel=true};}}}}}}}var b_dv:[2]Ast.Node.Index=undefined;if (z283(tree,&b_dv,u)) |bc_dv| {
if (std.mem.eql(u8, bc_dv.name, "@divTrunc") and bc_dv.params.len == 2) {
const l=z54(sem,bc_dv.params[0],depth + 1) orelse return null;const r=z54(sem,bc_dv.params[1],depth + 1) orelse return null;if (r.val==0) return null;return .{.val=l.val / r.val,.has_container_const=l.has_container_const or r.has_container_const,.has_shl_as_peel=l.has_shl_as_peel or r.has_shl_as_peel,};}}return null;}fn z250(alloc:Allocator,sem:*const SemanticIndex,raw_node:Ast.Node.Index) ![]const u8 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);const tag=tree.nodeTag(u);if (tag==.shl) {const lhs,const rhs=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,lhs);const ru=unwrapGrouped(tree,rhs);var b_sl:[2]Ast.Node.Index=undefined;if (z283(tree,&b_sl,lu)) |bc_sl| {
if (std.mem.eql(u8, bc_sl.name, "@as") and bc_sl.params.len == 2) {
const in_l=unwrapGrouped(tree,bc_sl.params[1]);
return std.fmt.allocPrint(alloc, "({s} << {s})", .{ trimSrc(tree, in_l), trimSrc(tree, ru) }); } }
} else if (tag==.add or tag==.sub or tag==.mul) {const lhs,const rhs=tree.nodeData(u).node_and_node;const l_str=try z250(alloc,sem,lhs);const r_str=try z250(alloc,sem,rhs);const op_s:[]const u8=switch (tag) {
.add => "+", .sub => "-", .mul => "*", else => unreachable, };
return std.fmt.allocPrint(alloc, "({s} {s} {s})", .{ l_str, op_s, r_str }); }
return stripOuterParensIfClean(trimSrc(tree,u));}fn isPtrToPtrType(raw_ty:[]const u8) bool {
var s = std.mem.trim(u8, raw_ty, " \t\r\n");
if (std.mem.indexOf(u8, s, "anyopaque") != null or std.mem.indexOf(u8, s, "align(") != null) return false;
if (std.mem.startsWith(u8, s, "?")) s = std.mem.trim(u8, s[1..], " \t\r\n");
if (std.mem.startsWith(u8, s, "[*]")) {
s = std.mem.trim(u8, s[3..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "[*:0]")) {
s = std.mem.trim(u8, s[5..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "*")) {
s = std.mem.trim(u8, s[1..], " \t\r\n");
} else return false;
if (std.mem.startsWith(u8, s, "const ")) s = std.mem.trim(u8, s[6..], " \t\r\n");
if (std.mem.startsWith(u8, s, "?")) s = std.mem.trim(u8, s[1..], " \t\r\n");
return std.mem.startsWith(u8, s, "*") or std.mem.startsWith(u8, s, "[*"); }
fn z201(raw_ty:[]const u8) bool {
var s = std.mem.trim(u8, raw_ty, " \t\r\n");
if (std.mem.indexOf(u8, s, "anyopaque") != null or std.mem.indexOf(u8, s, "align(") != null) return false;
if (std.mem.startsWith(u8, s, "?")) s = std.mem.trim(u8, s[1..], " \t\r\n");
return std.mem.startsWith(u8, s, "*") or std.mem.startsWith(u8, s, "[*"); }
fn z153(tree:*const Ast,parents:[]const u32,start_node:u32) bool {var cur=start_node;var steps:usize=0;while (steps < 32 and cur!=0) :(steps += 1) {const p=parents[cur];if (p==0) break;var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,@enumFromInt(p))) |bc| {
if (std.mem.eql(u8, bc.name, "@TypeOf") or std.mem.eql(u8, bc.name, "@sizeOf") or std.mem.eql(u8, bc.name, "@alignOf")) return true; }
cur=p;}return false;}fn isInsideTypeOf(tree:*const Ast,parents:[]const u32,start_node:u32) bool {var cur=start_node;var steps:usize=0;while (steps < 32 and cur!=0) :(steps += 1) {const p=parents[cur];if (p==0) break;var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,@enumFromInt(p))) |bc| {
if (std.mem.eql(u8, bc.name, "@TypeOf")) return true; }
cur=p;}return false;}fn z71(fn_ptr_ty:[]const u8,param_idx:usize) ?[]const u8 {
const fn_pos = std.mem.indexOf(u8, fn_ptr_ty, "fn") orelse return null;
const after_fn=fn_ptr_ty[fn_pos + 2 ..];
const lp = std.mem.indexOfScalar(u8, after_fn, '(') orelse return null;
var depth:usize=0;var rp_opt:?usize=null;for (after_fn[lp..],lp..) |ch,i| {
if (ch == '(') depth += 1 else if (ch == ')') {
depth -= 1;if (depth==0) {rp_opt=i;break;}}}const rp=rp_opt orelse return null;const params_slice=after_fn[lp + 1 .. rp];var cur_idx:usize=0;var seg_start:usize=0;var p_depth:usize=0;var i:usize=0;while (i<=params_slice.len) :(i += 1) {const at_end=(i==params_slice.len);
const ch: u8 = if (at_end) ',' else params_slice[i];
if (!at_end) {
if (ch == '(' or ch == '[') p_depth += 1 else if ((ch == ')' or ch == ']') and p_depth > 0) p_depth -= 1; }
if ((at_end or (ch == ',' and p_depth == 0))) {
if (cur_idx==param_idx) {
var seg = std.mem.trim(u8, params_slice[seg_start..i], " \t\r\n");
if (std.mem.indexOfScalar(u8, seg, ':')) |col| {
const before_col=seg[0..col];
if (std.mem.indexOfScalar(u8, before_col, '[') == null) {
seg = std.mem.trim(u8, seg[col + 1 ..], " \t\r\n"); } }
if (seg.len > 0) return seg;return null;}cur_idx += 1;seg_start=i + 1;}}return null;}fn z57(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?struct {val:u128,clean_str:[]const u8,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (tree.nodeTag(u)==.number_literal) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,u)) orelse return null;return .{ .val=lv,.clean_str=trimSrc(tree,u)};}if (z254(sem,u,false)) |ci| {return .{ .val=ci.val,.clean_str=ci.ident_str};}var b_as:[2]Ast.Node.Index=undefined;if (z283(tree,&b_as,u)) |bc_as| {
if (std.mem.eql(u8, bc_as.name, "@as") and bc_as.params.len == 2 and isAnyIntType(sem.canonType(trimSrc(tree, bc_as.params[0])))) {
const in_n=unwrapGrouped(tree,bc_as.params[1]);if (tree.nodeTag(in_n)==.number_literal) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,in_n)) orelse return null;return .{ .val=lv,.clean_str=trimSrc(tree,in_n)};}if (z254(sem,in_n,false)) |ci| {return .{ .val=ci.val,.clean_str=ci.ident_str};}}}return null;}fn z262(ty:[]const u8) ?[]const u8 {
if (std.mem.eql(u8, ty, "u8")) return "*u8";
if (std.mem.eql(u8, ty, "u16")) return "*u16";
if (std.mem.eql(u8, ty, "u32")) return "*u32";
if (std.mem.eql(u8, ty, "u64")) return "*u64";
if (std.mem.eql(u8, ty, "usize")) return "*usize";
if (std.mem.eql(u8, ty, "i8")) return "*i8";
if (std.mem.eql(u8, ty, "i16")) return "*i16";
if (std.mem.eql(u8, ty, "i32")) return "*i32";
if (std.mem.eql(u8, ty, "i64")) return "*i64";
if (std.mem.eql(u8, ty, "isize")) return "*isize";
if (std.mem.eql(u8, ty, "f32")) return "*f32";
if (std.mem.eql(u8, ty, "f64")) return "*f64";
if (std.mem.eql(u8, ty, "bool")) return "*bool";
return null;}fn isBitExactF64ToF32Literal(raw_lit:[]const u8) bool {
const s = std.mem.trim(u8, raw_lit, " \t\r\n");
if (s.len==0) return false;const vf64=std.fmt.parseFloat(f64,s) catch return false;const vf32_direct=std.fmt.parseFloat(f32,s) catch return false;if (!std.math.isFinite(vf64) or !std.math.isFinite(vf32_direct)) return false;const vf32_via_f64:f32=@floatCast(vf64);return @as(u32,@bitCast(vf32_direct))==@as(u32,@bitCast(vf32_via_f64));}fn hasEnclosingReturn(tree:*const Ast,parents:[]const u32,start_n:u32) bool {var p=parents[start_n];while (p!=0) :(p=parents[p]) {
if (tree.nodeTag(@enumFromInt(p)) == .@"return") return true; }
return false;}fn isManyItemPtrType(raw_ty:[]const u8) bool {
const t = std.mem.trim(u8, raw_ty, " \t\r\n");
return std.mem.startsWith(u8, t, "[*]") or std.mem.startsWith(u8, t, "[*:"); }
fn isExactPowerOfTwoFloatLit(raw:[]const u8) bool {
const s = std.mem.trim(u8, raw, " \t\r\n");
return std.mem.eql(u8, s, "0.0") or std.mem.eql(u8, s, "0.5") or std.mem.eql(u8, s, "1.0") or
std.mem.eql(u8, s, "2.0") or std.mem.eql(u8, s, "4.0") or std.mem.eql(u8, s, "0.25") or
std.mem.eql(u8, s, "0.125") or std.mem.eql(u8, s, "0.0625"); }
fn isNonNegLitNode(tree:*const Ast,node:Ast.Node.Index) bool {const u=unwrapGrouped(tree,node);return switch (tree.nodeTag(u)) {.number_literal,.char_literal=>true,else=>false,};}fn z55(tree:*const Ast,raw_node:Ast.Node.Index,depth:usize) ?u128 {if (depth > 16) return null;const u=unwrapGrouped(tree,raw_node);return switch (tree.nodeTag(u)) {.number_literal,.char_literal=>parseNonNegIntOrCharLit(trimSrc(tree,u)),.shl=>{const lhs,const rhs=tree.nodeData(u).node_and_node;const lv=z55(tree,lhs,depth + 1) orelse return null;const rv=z55(tree,rhs,depth + 1) orelse return null;if (rv>=64 or lv > (@as(u128,std.math.maxInt(u64)) >> @intCast(rv))) return null;return lv << @intCast(rv);},.shr=>{const lhs,const rhs=tree.nodeData(u).node_and_node;const lv=z55(tree,lhs,depth + 1) orelse return null;const rv=z55(tree,rhs,depth + 1) orelse return null;if (rv>=64) return null;return lv >> @intCast(rv);},.bit_and=>{const lhs,const rhs=tree.nodeData(u).node_and_node;const lv=z55(tree,lhs,depth + 1) orelse return null;const rv=z55(tree,rhs,depth + 1) orelse return null;return lv & rv;},.bit_or=>{const lhs,const rhs=tree.nodeData(u).node_and_node;const lv=z55(tree,lhs,depth + 1) orelse return null;
const rv=z55(tree,rhs,depth + 1) orelse return null;return lv | rv;},.bit_xor=>{const lhs,const rhs=tree.nodeData(u).node_and_node;const lv=z55(tree,lhs,depth + 1) orelse return null;const rv=z55(tree,rhs,depth + 1) orelse return null;return lv ^ rv;},else=>null,};}fn z233(ty:[]const u8) ?u128 {
if (std.mem.eql(u8, ty, "usize")) return std.math.maxInt(u32);
if (std.mem.eql(u8, ty, "isize")) return std.math.maxInt(i32);
return maxValueOfNarrowInt(ty);}fn fitsNonNegComptimeIntInType(tree:*const Ast,raw_node:Ast.Node.Index,ty:[]const u8) bool {const lv=z55(tree,raw_node,0) orelse return false;const mv=z233(ty) orelse return false;return lv<=mv;}fn z140(sem:*const SemanticIndex,raw_ty:[]const u8) bool {
const t = sem.canonType(std.mem.trim(u8, raw_ty, " \t\r\n"));
if (std.mem.eql(u8, t, "u32") or std.mem.eql(u8, t, "i32")) return true;
if (std.mem.eql(u8, t, "MbstateT") or std.mem.eql(u8, t, "mbstate_t")) {
var s_it=sem.struct_fields.iterator();while (s_it.next()) |sf| {
if (std.mem.startsWith(u8, sf.key_ptr.*, t) and sf.key_ptr.len > t.len and sf.key_ptr.*[t.len] == '.') {
const fty = sem.canonType(std.mem.trim(u8, sf.value_ptr.*, " \t\r\n"));
if (std.mem.indexOf(u8, fty, "64") != null or std.mem.indexOf(u8, fty, "usize") != null or std.mem.indexOf(u8, fty, "isize") != null or std.mem.indexOf(u8, fty, "*") != null or std.mem.indexOf(u8, fty, "128") != null) {
return false;}}}return true;}return false;}fn z260(ty_raw:[]const u8) ?usize {
var t = std.mem.trim(u8, ty_raw, " \t\r\n");
while (std.mem.startsWith(u8, t, "?")) t = std.mem.trim(u8, t[1..], " \t\r\n");
if (std.mem.startsWith(u8, t, "[*]") or std.mem.startsWith(u8, t, "*")) return 8;
if (std.mem.eql(u8, t, "u8") or std.mem.eql(u8, t, "i8") or std.mem.eql(u8, t, "bool")) return 1;
if (std.mem.eql(u8, t, "u16") or std.mem.eql(u8, t, "i16") or std.mem.eql(u8, t, "c_short") or std.mem.eql(u8, t, "c_ushort")) return 2;
if (std.mem.eql(u8, t, "u32") or std.mem.eql(u8, t, "i32") or std.mem.eql(u8, t, "f32") or std.mem.eql(u8, t, "c_int") or std.mem.eql(u8, t, "c_uint")) return 4;
if (std.mem.eql(u8, t, "u64") or std.mem.eql(u8, t, "i64") or std.mem.eql(u8, t, "f64") or std.mem.eql(u8, t, "usize") or std.mem.eql(u8, t, "isize") or std.mem.eql(u8, t, "c_long") or std.mem.eql(u8, t, "c_ulong")) return 8;
return null;}fn isArrayElemAlignedForMidPtr(sem:*const SemanticIndex,addr_sub_m:Ast.Node.Index,mid_ty_raw:[]const u8) bool {const arr_ty_raw=exactStaticType(sem,addr_sub_m,0) orelse return false;
const arr_ty = std.mem.trim(u8, arr_ty_raw, " \t\r\n");
if (!std.mem.startsWith(u8, arr_ty, "[")) return false;
const close_br = std.mem.indexOfScalar(u8, arr_ty, ']') orelse return false;
const arr_elem_ty = sem.canonType(std.mem.trim(u8, arr_ty[close_br + 1 ..], " \t\r\n"));
var mid_t = sem.canonType(std.mem.trim(u8, mid_ty_raw, " \t\r\n"));
while (std.mem.startsWith(u8, mid_t, "?")) mid_t = std.mem.trim(u8, mid_t[1..], " \t\r\n");
var mid_elem_raw: []const u8 = "";
if (std.mem.startsWith(u8, mid_t, "[*]const ")) {
mid_elem_raw = mid_t["[*]const ".len..];
} else if (std.mem.startsWith(u8, mid_t, "[*]")) {
mid_elem_raw = mid_t["[*]".len..];
} else if (std.mem.startsWith(u8, mid_t, "*const ")) {
mid_elem_raw = mid_t["*const ".len..];
} else if (std.mem.startsWith(u8, mid_t, "*")) {
mid_elem_raw = mid_t["*".len..];
} else {return false;}
const mid_elem_ty = sem.canonType(std.mem.trim(u8, mid_elem_raw, " \t\r\n"));
if (std.mem.eql(u8,arr_elem_ty,mid_elem_ty)) return true;const a_align=z260(arr_elem_ty) orelse return false;const m_align=z260(mid_elem_ty) orelse return false;return a_align>=m_align;}fn z138(sem:*const SemanticIndex,raw_ty:[]const u8) bool {
var s = sem.canonType(std.mem.trim(u8, raw_ty, " \t\r\n"));
if (std.mem.startsWith(u8, s, "?")) s = std.mem.trim(u8, s[1..], " \t\r\n");
if (std.mem.startsWith(u8, s, "[*]")) {
s = std.mem.trim(u8, s[3..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "*")) {
s = std.mem.trim(u8, s[1..], " \t\r\n");
} else return false;
if (std.mem.startsWith(u8, s, "const ")) s = std.mem.trim(u8, s[6..], " \t\r\n");
if (std.mem.startsWith(u8, s, "align(")) return false;
return z140(sem,s);}fn z139(sem:*const SemanticIndex,raw_node:Ast.Node.Index) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (tree.nodeTag(u)==.address_of) {const sub=unwrapGrouped(tree,tree.nodeData(u).node);if (exactStaticType(sem,sub,0)) |sty| {return z140(sem,sty);}return false;}if (exactStaticType(sem,u,0)) |pty| {return z138(sem,pty);}return false;}fn z166(ty:[]const u8) bool {
const t = std.mem.trim(u8, ty, " \t\r\n");
return std.mem.eql(u8, t, "[*]u8") or
std.mem.eql(u8, t, "[*]const u8") or
std.mem.eql(u8, t, "[*]BYTE") or
std.mem.eql(u8, t, "[*]const BYTE") or
std.mem.eql(u8, t, "?*anyopaque") or
std.mem.eql(u8, t, "?*const anyopaque") or
std.mem.eql(u8, t, "*anyopaque") or
std.mem.eql(u8, t, "*const anyopaque"); }
fn z168(sem:*const SemanticIndex,raw_ty:[]const u8) bool {
var cur = sem.canonType(std.mem.trim(u8, raw_ty, " \t\r\n"));
var depth:usize=0;while (depth < 6) :(depth += 1) {
cur = std.mem.trim(u8, cur, " \t\r\n");
if (std.mem.startsWith(u8, cur, "const ")) {
cur = std.mem.trim(u8, cur[6..], " \t\r\n"); }
if (std.mem.startsWith(u8, cur, "volatile ")) {
cur = std.mem.trim(u8, cur[9..], " \t\r\n"); }
if (std.mem.startsWith(u8, cur, "align(")) return false;
cur=sem.canonType(cur);
if (std.mem.eql(u8, cur, "u8") or std.mem.eql(u8, cur, "i8")) return true;
if (cur.len >= 3 and cur[0] == '[') {
if (std.mem.indexOfScalar(u8, cur, ']')) |rb| {
cur=cur[rb + 1 ..];continue;}}break;}return false;}fn z165(sem:*const SemanticIndex,raw_ty:[]const u8) bool {
var s = sem.canonType(std.mem.trim(u8, raw_ty, " \t\r\n"));
if (std.mem.startsWith(u8, s, "?")) {
s = std.mem.trim(u8, s[1..], " \t\r\n"); }
if (std.mem.startsWith(u8, s, "[*:")) {
const rb = std.mem.indexOfScalar(u8, s, ']') orelse return false;
s = std.mem.trim(u8, s[rb + 1 ..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "[*]")) {
s = std.mem.trim(u8, s[3..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "*")) {
s = std.mem.trim(u8, s[1..], " \t\r\n");
} else {return false;}
if (std.mem.startsWith(u8, s, "const ") or std.mem.startsWith(u8, s, "const\t")) {
s = std.mem.trim(u8, s[6..], " \t\r\n"); }
if (std.mem.startsWith(u8, s, "volatile ") or std.mem.startsWith(u8, s, "volatile\t")) {
s = std.mem.trim(u8, s[9..], " \t\r\n"); }
if (std.mem.startsWith(u8, s, "align(")) return false;
s=sem.canonType(s);
if (std.mem.eql(u8, s, "anyopaque")) return true;
return z168(sem,s);}fn z164(sem:*const SemanticIndex,raw_ty:[]const u8) bool {
var s = sem.canonType(std.mem.trim(u8, raw_ty, " \t\r\n"));
if (std.mem.startsWith(u8, s, "?")) {
s = std.mem.trim(u8, s[1..], " \t\r\n"); }
if (std.mem.startsWith(u8, s, "[*:")) {
const rb = std.mem.indexOfScalar(u8, s, ']') orelse return false;
s = std.mem.trim(u8, s[rb + 1 ..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "[*]")) {
s = std.mem.trim(u8, s[3..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "*")) {
s = std.mem.trim(u8, s[1..], " \t\r\n");
} else {return false;}
if (!std.mem.startsWith(u8, s, "const ") and !std.mem.startsWith(u8, s, "const\t")) return false;
s = std.mem.trim(u8, s[6..], " \t\r\n");
if (std.mem.startsWith(u8, s, "align(")) return false;
s=sem.canonType(s);
if (std.mem.eql(u8, s, "anyopaque")) return true;
return z168(sem,s);}fn z167(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?[]const u8 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (tree.nodeTag(u)==.string_literal) {
return "*const [0:0]u8"; }
var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,u)) |bc| {
if (std.mem.eql(u8, bc.name, "@constCast") and bc.params.len == 1) {
return z167(sem,bc.params[0]);}}if (tree.nodeTag(u)==.address_of) {const sub=unwrapGrouped(tree,tree.nodeData(u).node);if (exactStaticType(sem,sub,0)) |sty| {if (z168(sem,sty)) return sty;}return null;}if (exactStaticType(sem,u,0)) |pty| {if (z165(sem,pty)) return pty;}return null;}fn z271(s_in:[]const u8) []const u8 {
var s = std.mem.trim(u8, s_in, " \t\r\n");
while (true) {
if (std.mem.startsWith(u8, s, "const ") or std.mem.startsWith(u8, s, "const\t")) {
s = std.mem.trim(u8, s[6..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "volatile ")) {
s = std.mem.trim(u8, s[9..], " \t\r\n");
} else if (std.mem.startsWith(u8, s, "align(")) {
if (std.mem.indexOfScalar(u8, s, ')')) |rp| {
s = std.mem.trim(u8, s[rp + 1 ..], " \t\r\n");
} else break;} else break;}return s;}fn z72(raw_container_ty:[]const u8) ?[]const u8 {
const t = std.mem.trim(u8, raw_container_ty, " \t\r\n");
if (t.len < 3) return null;
if (t[0] == '[') {
const rb = std.mem.indexOfScalar(u8, t, ']') orelse return null;
const elem=z271(t[rb + 1 ..]);if (elem.len > 0) return elem;
} else if (t[0] == '*') {
const inner=z271(t[1..]);
if (inner.len > 2 and inner[0] == '[') {
const rb = std.mem.indexOfScalar(u8, inner, ']') orelse return null;
const inside_br = std.mem.trim(u8, inner[1..rb], " \t");
if (inside_br.len > 0 and inside_br[0] != '*') {
const elem=z271(inner[rb + 1 ..]);if (elem.len > 0) return elem;}}}return null;}fn z70(raw_ptr_ty:[]const u8) ?[]const u8 {
const t = std.mem.trim(u8, raw_ptr_ty, " \t\r\n");
if (t.len < 2 or t[0] != '*') return null;
const elem=z271(t[1..]);if (elem.len > 0) return elem;return null;}fn z73(raw_opt_ty:[]const u8) ?[]const u8 {
const t = std.mem.trim(u8, raw_opt_ty, " \t\r\n");
if (t.len < 2 or t[0] != '?') return null;
return std.mem.trim(u8, t[1..], " \t\r\n"); }
fn z68(raw_ty:[]const u8) ?[]const u8 {
var t = std.mem.trim(u8, raw_ty, " \t\r\n");
if (t.len > 0 and t[0] == '?') t = std.mem.trim(u8, t[1..], " \t\r\n");
if (t.len > 0 and t[0] == '*') t = z271(t[1..]);
for (t) |c| {
if (!((c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_')) return null; }
return if (t.len > 0) t else null;}fn buildSemanticIndex(alloc:Allocator,tree:*const Ast) !SemanticIndex {const parents=try z12(alloc,tree);var fn_scopes:std.ArrayListUnmanaged(FnScopeInfo)=.empty;var local_decls:std.ArrayListUnmanaged(LocalDeclInfo)=.empty;var type_aliases:std.StringHashMapUnmanaged([]const u8)=.empty;var struct_types:std.StringHashMapUnmanaged(void)=.empty;var struct_fields:std.StringHashMapUnmanaged([]const u8)=.empty;var container_decls:std.StringHashMapUnmanaged([]const u8)=.empty;var container_var_decls:std.StringHashMapUnmanaged(bool)=.empty;var unique_fns:std.StringHashMapUnmanaged(?FnScopeInfo)=.empty;var qual_fns:std.StringHashMapUnmanaged(FnScopeInfo)=.empty;var q_true:?bool=null;var q_false:?bool=null;var container_names:std.AutoHashMapUnmanaged(u32,[]const u8)=.empty;{var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);if (tree.fullVarDecl(node)) |vd| {const name_tok=vd.ast.mut_token + 1;if (tree.tokenTag(name_tok)==.identifier and tree.tokenTag(vd.ast.mut_token)==.keyword_const) {const vname=tree.tokenSlice(name_tok);if (vd.ast.init_node.unwrap()) |in_n| {const u_in=unwrapGrouped(tree,in_n);
switch (tree.nodeTag(u_in)) {.container_decl,.container_decl_trailing,.container_decl_two,.container_decl_two_trailing,.container_decl_arg,.container_decl_arg_trailing,=> {try container_names.put(alloc,@intFromEnum(u_in),vname);try struct_types.put(alloc,vname,{});var cbuf:[2]Ast.Node.Index=undefined;if (tree.fullContainerDecl(&cbuf,u_in)) |cd| {if (tree.tokenTag(cd.ast.main_token)==.keyword_struct or tree.tokenTag(cd.ast.main_token)==.keyword_union) {for (cd.ast.members) |mem| {if (tree.fullContainerField(mem)) |cf| {if (!cf.ast.tuple_like) {const fname=tree.tokenSlice(cf.ast.main_token);if (cf.ast.type_expr.unwrap()) |fte| {const fty=trimSrc(tree,fte);
const key = try std.fmt.allocPrint(alloc, "{s}.{s}", .{ vname, fname });
if (struct_fields.get(key)) |ex_fty| {if (!std.mem.eql(u8,ex_fty,fty)) {
try struct_fields.put(alloc, key, ""); }
} else {try struct_fields.put(alloc,key,fty);}}}} else if (tree.fullVarDecl(mem)) |mvd| {const mntok=mvd.ast.mut_token + 1;if (tree.tokenTag(mntok)==.identifier) {if (mvd.ast.type_node.unwrap()) |mtn| {const mname=tree.tokenSlice(mntok);const mty=trimSrc(tree,mtn);
const key = try std.fmt.allocPrint(alloc, "{s}.{s}", .{ vname, mname });
try container_decls.put(alloc,key,mty);if (tree.tokenTag(mvd.ast.mut_token)==.keyword_var) {try container_var_decls.put(alloc,key,true);}}}}}}}},.identifier=>{var p_chk=parents[ni];var in_blk=false;while (p_chk!=0) :(p_chk=parents[p_chk]) {const ptag=tree.nodeTag(@enumFromInt(p_chk));if (ptag==.block or ptag==.block_semicolon or ptag==.block_two or ptag==.block_two_semicolon) {in_blk=true;break;}}const rhs_s=trimSrc(tree,u_in);if (!in_blk) {if (isConcretePrimitiveType(rhs_s)) {try type_aliases.put(alloc,vname,rhs_s);}
} else if (std.mem.startsWith(u8, vname, "__c2z_anon_") and (std.mem.startsWith(u8, rhs_s, "union_unnamed_") or std.mem.startsWith(u8, rhs_s, "struct_unnamed_"))) {
if (type_aliases.get(vname)) |ex_ta| {
if (!std.mem.eql(u8, ex_ta, rhs_s)) try type_aliases.put(alloc, vname, "");
} else {try type_aliases.put(alloc,vname,rhs_s);}}},.array_type,.array_type_sentinel,.ptr_type_aligned,.ptr_type_sentinel,.ptr_type,.ptr_type_bit_range=>{var p_chk=parents[ni];var in_blk=false;while (p_chk!=0) :(p_chk=parents[p_chk]) {const ptag=tree.nodeTag(@enumFromInt(p_chk));if (ptag==.block or ptag==.block_semicolon or ptag==.block_two or ptag==.block_two_semicolon) {in_blk=true;break;}}if (!in_blk) {const rhs_s=trimSrc(tree,u_in);try type_aliases.put(alloc,vname,rhs_s);}},else=>{},}}}}}}var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);const tag=tree.nodeTag(node);if (tag==.fn_decl) {const proto_node,const body_node=tree.nodeData(node).node_and_node;var fbuf:[1]Ast.Node.Index=undefined;if (tree.fullFnProto(&fbuf,proto_node)) |fp| {
const fn_name = if (fp.name_token) |nt| tree.tokenSlice(nt) else "";
const ret_s = if (fp.ast.return_type.unwrap()) |rn| trimSrc(tree, rn) else "";
const b_first=tree.firstToken(body_node);const b_last=tree.lastToken(body_node);var is_gen=false;var plist:std.ArrayListUnmanaged(LocalDeclInfo)=.empty;var pit=fp.iterate(tree);while (pit.next()) |param| {if (param.comptime_noalias!=null or param.anytype_ellipsis3!=null) is_gen=true;
const pty = if (param.type_expr) |te| trimSrc(tree, te) else "";
if (pty.len == 0 or std.mem.eql(u8, pty, "type") or std.mem.indexOf(u8, pty, "anytype") != null) is_gen = true;
if (param.name_token) |pnt| {const pname=tree.tokenSlice(pnt);try plist.append(alloc,.{
.decl_node = ni, .name = pname, .ty_str = pty, .init_str = "", .is_const = true, .is_global_or_container = false, .scope_first_tok = b_first, .scope_last_tok = b_last, .decl_first_tok = pnt, .decl_last_tok = pnt, }); } }
var p=parents[ni];
var struct_owner: []const u8 = "";
while (p!=0) :(p=parents[p]) {if (container_names.get(p)) |cn| {struct_owner=cn;break;}}const qual=if (struct_owner.len > 0 and fn_name.len > 0)
try std.fmt.allocPrint(alloc, "{s}.{s}", .{ struct_owner, fn_name })
else
fn_name;const fsi=FnScopeInfo{.fn_node=ni,.qual_name=qual,.short_name=fn_name,.ret_ty_str=ret_s,.payload_ret_ty=z270(ret_s),.is_generic=is_gen,.body_first_tok=b_first,.body_last_tok=b_last,.params=plist.items,};try fn_scopes.append(alloc,fsi);if (fn_name.len > 0) {const gop=try unique_fns.getOrPut(alloc,fn_name);if (!gop.found_existing) {gop.value_ptr.*=fsi;} else {
gop.value_ptr.* = null; // ambiguous short name
}if (struct_owner.len > 0) {try qual_fns.put(alloc,qual,fsi);}}}} else if (tree.fullVarDecl(node)) |vd| {const name_tok=vd.ast.mut_token + 1;if (tree.tokenTag(name_tok)==.identifier) {const vname=tree.tokenSlice(name_tok);const is_const=tree.tokenTag(vd.ast.mut_token)==.keyword_const;
var ty_s: []const u8 = "";
var init_s: []const u8 = "";
if (vd.ast.type_node.unwrap()) |tn| {ty_s=trimSrc(tree,tn);}if (vd.ast.init_node.unwrap()) |in_n| {const u_in=unwrapGrouped(tree,in_n);init_s=trimSrc(tree,u_in);if (ty_s.len==0) {var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,u_in)) |bc| {
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
ty_s=trimSrc(tree,bc.params[0]);init_s=trimSrc(tree,unwrapGrouped(tree,bc.params[1]));}}}}var p=parents[ni];var s_first:u32=0;var s_last:u32=@intCast(tree.tokens.len - 1);var is_glob=true;while (p!=0) :(p=parents[p]) {const pni:Ast.Node.Index=@enumFromInt(p);switch (tree.nodeTag(pni)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{s_first=tree.firstToken(pni);s_last=tree.lastToken(pni);is_glob=false;break;},.container_decl,.container_decl_trailing,.container_decl_two,.container_decl_two_trailing,.container_decl_arg,.container_decl_arg_trailing,=> {s_first=tree.firstToken(pni);s_last=tree.lastToken(pni);is_glob=true;break;},else=>{},}}if (is_glob and is_const) {
if (std.mem.eql(u8, vname, "@\"true\"") and std.mem.eql(u8, init_s, "1")) q_true = true;
if (std.mem.eql(u8, vname, "@\"false\"") and std.mem.eql(u8, init_s, "0")) q_false = false; }
try local_decls.append(alloc,.{.decl_node=ni,.name=vname,.ty_str=ty_s,.init_str=init_s,.init_node=if (vd.ast.init_node.unwrap()) |in_n| @intFromEnum(in_n) else 0,.is_const=is_const,.is_global_or_container=is_glob,.scope_first_tok=s_first,.scope_last_tok=s_last,.decl_first_tok=tree.firstToken(node),.decl_last_tok=tree.lastToken(node),});}
} else if (tag == .@"for" or tag == .for_simple) {
if (tree.fullFor(node)) |ff| {const ptok=ff.payload_token;if (ff.ast.inputs.len==1 and tree.nodeTag(ff.ast.inputs[0])==.for_range) {if (ptok > 0 and ptok < tree.tokens.len and tree.tokenTag(ptok)==.identifier) {const cap_name=tree.tokenSlice(ptok);
if (!std.mem.eql(u8, cap_name, "_")) {
try local_decls.append(alloc,.{
.decl_node = ni, .name = cap_name, .ty_str = "usize", .init_str = "", .init_node = 0, .is_const = true, .is_global_or_container = false, .scope_first_tok = tree.firstToken(ff.ast.then_expr), .scope_last_tok = tree.lastToken(ff.ast.then_expr), .decl_first_tok = ptok, .decl_last_tok = ptok, }); } }
} else if (ff.ast.inputs.len==1 and tree.nodeTag(ff.ast.inputs[0])!=.for_range) {if (ptok > 0 and ptok < tree.tokens.len and tree.tokenTag(ptok)==.identifier) {const cap_name=tree.tokenSlice(ptok);
if (!std.mem.eql(u8, cap_name, "_")) {
try local_decls.append(alloc,.{
.decl_node = ni, .name = cap_name, .ty_str = "", .init_str = "", .init_node = @intFromEnum(ff.ast.inputs[0]), .is_for_elem_capture = true, .is_const = true, .is_global_or_container = false, .scope_first_tok = tree.firstToken(ff.ast.then_expr), .scope_last_tok = tree.lastToken(ff.ast.then_expr), .decl_first_tok = ptok, .decl_last_tok = ptok, }); } }
} else if (ff.ast.inputs.len==2 and tree.nodeTag(ff.ast.inputs[0])!=.for_range and tree.nodeTag(ff.ast.inputs[1])==.for_range) {if (ptok > 0 and ptok < tree.tokens.len and tree.tokenTag(ptok)==.identifier) {const cap_name=tree.tokenSlice(ptok);
if (!std.mem.eql(u8, cap_name, "_")) {
try local_decls.append(alloc,.{
.decl_node = ni, .name = cap_name, .ty_str = "", .init_str = "", .init_node = @intFromEnum(ff.ast.inputs[0]), .is_for_elem_capture = true, .is_const = true, .is_global_or_container = false, .scope_first_tok = tree.firstToken(ff.ast.then_expr), .scope_last_tok = tree.lastToken(ff.ast.then_expr), .decl_first_tok = ptok, .decl_last_tok = ptok, }); }
if (ptok + 2 < tree.tokens.len and tree.tokenTag(ptok + 1)==.comma and tree.tokenTag(ptok + 2)==.identifier) {const idx_name=tree.tokenSlice(ptok + 2);
if (!std.mem.eql(u8, idx_name, "_")) {
try local_decls.append(alloc,.{
.decl_node = ni, .name = idx_name, .ty_str = "usize", .init_str = "", .init_node = 0, .is_const = true, .is_global_or_container = false, .scope_first_tok = tree.firstToken(ff.ast.then_expr), .scope_last_tok = tree.lastToken(ff.ast.then_expr), .decl_first_tok = ptok + 2, .decl_last_tok = ptok + 2, }); } } } } }
} else if (tag == .@"if" or tag == .if_simple) {
if (tree.fullIf(node)) |fi| {if (fi.payload_token) |ptok| {if (ptok > 0 and ptok < tree.tokens.len and tree.tokenTag(ptok)==.identifier) {const cap_name=tree.tokenSlice(ptok);
if (!std.mem.eql(u8, cap_name, "_")) {
try local_decls.append(alloc,.{
.decl_node = ni, .name = cap_name, .ty_str = "", .init_str = "", .init_node = @intFromEnum(fi.ast.cond_expr), .is_if_opt_capture = true, .is_const = true, .is_global_or_container = false, .scope_first_tok = tree.firstToken(fi.ast.then_expr), .scope_last_tok = tree.lastToken(fi.ast.then_expr), .decl_first_tok = ptok, .decl_last_tok = ptok, }); } } } } } }
var sem_res=SemanticIndex{.tree=tree,.parents=parents,.fn_scopes=fn_scopes.items,.local_decls=local_decls.items,.type_aliases=type_aliases,.struct_types=struct_types,.struct_fields=struct_fields,.container_decls=container_decls,.container_var_decls=container_var_decls,.unique_fns=unique_fns,.qual_fns=qual_fns,.quoted_true_zero_one=q_true,.quoted_false_zero_one=q_false,};for (0..2) |_| {for (local_decls.items) |*ld| {if (ld.ty_str.len==0) {if (ld.init_str.len > 0) {if (sem_res.resolveIdent(ld.decl_first_tok,ld.init_str)) |ri| {if (!ri.shadowed and ri.decl.ty_str.len > 0) {ld.ty_str=ri.decl.ty_str;continue;}}}if (ld.init_node!=0) {const u_in=unwrapGrouped(tree,@enumFromInt(ld.init_node));if (ld.is_for_elem_capture) {if (exactStaticType(&sem_res,u_in,0)) |cty| {if (z72(cty)) |elem_ty| {ld.ty_str=sem_res.canonType(elem_ty);continue;}}} else if (ld.is_if_opt_capture) {if (exactStaticType(&sem_res,u_in,0)) |oty| {if (z73(oty)) |pay_ty| {ld.ty_str=sem_res.canonType(pay_ty);continue;}}} else if (tree.nodeTag(u_in)==.address_of) {const sub=tree.nodeData(u_in).node;if (exactStaticType(&sem_res,sub,0)) |sty| {if (sty.len > 0) {
ld.ty_str = try std.fmt.allocPrint(alloc, "*{s}", .{sty});
continue;}}} else if (exactStaticType(&sem_res,u_in,0)) |sty| {if (sty.len > 0) {ld.ty_str=sty;continue;}}}}}}return sem_res;}fn exactStaticType(sem:*const SemanticIndex,raw_node:Ast.Node.Index,depth:usize) ?[]const u8 {if (depth > 28) return null;const tree=sem.tree;const node=unwrapGrouped(tree,raw_node);const tag=tree.nodeTag(node);switch (tag) {.identifier=>{const s=tree.getNodeSource(node);
if (std.mem.eql(u8, s, "true") or std.mem.eql(u8, s, "false")) return "bool";
if (std.mem.eql(u8, s, "null") or std.mem.eql(u8, s, "undefined")) return null;
if (sem.resolveIdent(tree.firstToken(node),s)) |ri| {if (!ri.shadowed and ri.decl.ty_str.len > 0) {return sem.canonType(ri.decl.ty_str);}}return null;},.builtin_call,.builtin_call_comma,.builtin_call_two,.builtin_call_two_comma=>{var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,node) orelse return null;
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
return sem.canonType(trimSrc(tree,bc.params[0]));}
if (std.mem.eql(u8, bc.name, "@intFromBool") and bc.params.len == 1) {
return "u1"; }
if (std.mem.eql(u8, bc.name, "@intFromPtr") and bc.params.len == 1) {
return "usize"; }
if (std.mem.eql(u8, bc.name, "@byteSwap") and bc.params.len == 1) {
return exactStaticType(sem,bc.params[0],depth + 1);}
if ((std.mem.eql(u8, bc.name, "@clz") or std.mem.eql(u8, bc.name, "@ctz") or std.mem.eql(u8, bc.name, "@popCount")) and bc.params.len == 1) {
const pty=exactStaticType(sem,bc.params[0],depth + 1) orelse return null;
if (std.mem.eql(u8, pty, "u8") or std.mem.eql(u8, pty, "i8")) return "u4";
if (std.mem.eql(u8, pty, "u16") or std.mem.eql(u8, pty, "i16")) return "u5";
if (std.mem.eql(u8, pty, "u32") or std.mem.eql(u8, pty, "i32")) return "u6";
if (std.mem.eql(u8, pty, "u64") or std.mem.eql(u8, pty, "i64")) return "u7";
return null;}
if (std.mem.eql(u8, bc.name, "@constCast") and bc.params.len == 1) {
if (exactStaticType(sem,bc.params[0],depth + 1)) |cpty_raw| {
const cpty = std.mem.trim(u8, cpty_raw, " \t\r\n");
if (std.mem.indexOf(u8, cpty, "anyopaque") == null and std.mem.indexOf(u8, cpty, "align(") == null) {
if (std.mem.eql(u8, cpty, "[*]const u8")) return "[*]u8";
if (std.mem.eql(u8, cpty, "?[*]const u8")) return "?[*]u8";
if (std.mem.eql(u8, cpty, "[*:0]const u8")) return "[*:0]u8";
if (std.mem.eql(u8, cpty, "?[*:0]const u8")) return "?[*:0]u8";
if (std.mem.eql(u8, cpty, "*const u8")) return "*u8";
if (std.mem.eql(u8, cpty, "?*const u8")) return "?*u8";
if (std.mem.eql(u8, cpty, "[*]const u32")) return "[*]u32";
if (std.mem.eql(u8, cpty, "?[*]const u32")) return "?[*]u32";
if (std.mem.eql(u8, cpty, "[*]const i32")) return "[*]i32";
if (std.mem.eql(u8, cpty, "?[*]const i32")) return "?[*]i32"; } }
return null;}
if (std.mem.eql(u8, bc.name, "@min") and bc.params.len == 2) {
if (!z66(sem,bc.params[0],0) or !z66(sem,bc.params[1],0)) return null;const lt=exactStaticType(sem,bc.params[0],depth + 1) orelse return null;const rt=exactStaticType(sem,bc.params[1],depth + 1) orelse return null;if (std.mem.eql(u8,lt,rt)) return lt;if (isUnsignedIntAtLeast2(lt) and isUnsignedIntAtLeast2(rt)) {if (isStrictValueSubtype(lt,rt)) return lt;if (isStrictValueSubtype(rt,lt)) return rt;}return null;}
if (std.mem.eql(u8, bc.name, "@max") and bc.params.len == 2) {
const lt=exactStaticType(sem,bc.params[0],depth + 1) orelse return null;const rt=exactStaticType(sem,bc.params[1],depth + 1) orelse return null;if (std.mem.eql(u8,lt,rt)) return lt;if (isStrictValueSubtype(rt,lt)) return lt;if (isStrictValueSubtype(lt,rt)) return rt;return null;}
if ((std.mem.eql(u8, bc.name, "@rem") or std.mem.eql(u8, bc.name, "@divTrunc") or std.mem.eql(u8, bc.name, "@mod") or std.mem.eql(u8, bc.name, "@divExact") or std.mem.eql(u8, bc.name, "@divFloor")) and bc.params.len == 2) {
const lt=exactStaticType(sem,bc.params[0],depth + 1);const rt=exactStaticType(sem,bc.params[1],depth + 1);if (lt!=null and rt!=null) {if (std.mem.eql(u8,lt.?,rt.?)) return lt.?;if (isStrictValueSubtype(rt.?,lt.?)) return lt.?;if (isStrictValueSubtype(lt.?,rt.?)) return rt.?;}const p0u=unwrapGrouped(tree,bc.params[0]);const p1u=unwrapGrouped(tree,bc.params[1]);var p1_is_ci=isNonNegLitNode(tree,p1u);if (!p1_is_ci) {var b_sz:[2]Ast.Node.Index=undefined;if (z283(tree,&b_sz,p1u)) |bc_sz| {
if (std.mem.eql(u8, bc_sz.name, "@sizeOf") or std.mem.eql(u8, bc_sz.name, "@alignOf") or std.mem.eql(u8, bc_sz.name, "@bitSizeOf")) p1_is_ci = true; } }
if (lt!=null and (p1_is_ci or fitsNonNegComptimeIntInType(tree,p1u,lt.?))) return lt.?;if (rt!=null and (isNonNegLitNode(tree,p0u) or fitsNonNegComptimeIntInType(tree,p0u,rt.?))) return rt.?;return null;}
if (std.mem.eql(u8, bc.name, "@sizeOf") or std.mem.eql(u8, bc.name, "@alignOf") or std.mem.eql(u8, bc.name, "@offsetOf")) {
return null; // comptime_int
}return null;},.array_access=>{const arr_n,_=tree.nodeData(node).node_and_node;const arr_ty=exactStaticType(sem,arr_n,depth + 1) orelse return null;if (z72(arr_ty)) |elem| {return sem.canonType(elem);}return null;},.slice_open,.slice,.slice_sentinel=>{const sl=tree.fullSlice(node) orelse return null;const base_ty=exactStaticType(sem,sl.ast.sliced,depth + 1) orelse return null;
const bt = std.mem.trim(u8, base_ty, " \t\r\n");
if (std.mem.startsWith(u8, bt, "[]")) return bt;
return null;},.deref=>{const ptr_n=tree.nodeData(node).node;const ptr_ty=exactStaticType(sem,ptr_n,depth + 1) orelse return null;if (z70(ptr_ty)) |elem| {return sem.canonType(elem);}return null;},.unwrap_optional=>{const opt_n,_=tree.nodeData(node).node_and_token;const opt_ty=exactStaticType(sem,opt_n,depth + 1) orelse return null;if (z73(opt_ty)) |pay| {return sem.canonType(pay);}return null;
}, .@"orelse" => {
const opt_n,const rhs_n=tree.nodeData(node).node_and_node;const opt_ty=exactStaticType(sem,opt_n,depth + 1) orelse return null;const pay=z73(opt_ty) orelse return null;const pay_ty=sem.canonType(pay);const ru=unwrapGrouped(tree,rhs_n);const rtag=tree.nodeTag(ru);
if (rtag == .@"return" or rtag == .@"break" or rtag == .@"continue" or rtag == .unreachable_literal or
(rtag == .identifier and std.mem.eql(u8, tree.getNodeSource(ru), "unreachable"))) {
return pay_ty;}if (exactStaticType(sem,ru,depth + 1)) |rty| {if (std.mem.eql(u8,rty,pay_ty)) return pay_ty;}return null;},.field_access=>{const base_n,const ftok=tree.nodeData(node).node_and_token;const fname=tree.tokenSlice(ftok);
if (std.mem.eql(u8, fname, "len")) {
const base_ty=exactStaticType(sem,base_n,depth + 1) orelse return null;
const bt = std.mem.trim(u8, base_ty, " ");
if (std.mem.startsWith(u8, bt, "[]")) return "usize"; }
if (exactStaticType(sem,base_n,depth + 1)) |base_ty| {if (z68(base_ty)) |sname| {var kbuf:[256]u8=undefined;
if (std.fmt.bufPrint(&kbuf, "{s}.{s}", .{ sname, fname })) |k| {
if (sem.struct_fields.get(k)) |fty| {if (fty.len > 0) return sem.canonType(fty);}} else |_| {}}} else {const bu=unwrapGrouped(tree,base_n);if (tree.nodeTag(bu)==.identifier) {var kbuf:[256]u8=undefined;
if (std.fmt.bufPrint(&kbuf, "{s}.{s}", .{ tree.getNodeSource(bu), fname })) |k| {
if (sem.container_decls.get(k)) |dty| {return sem.canonType(dty);}} else |_| {}}}return null;},.call,.call_comma,.call_one,.call_one_comma=>{var cbuf:[1]Ast.Node.Index=undefined;const fc=tree.fullCall(&cbuf,node) orelse return null;const callee=unwrapGrouped(tree,fc.ast.fn_expr);var fsi_opt:?FnScopeInfo=null;if (tree.nodeTag(callee)==.identifier) {if (sem.unique_fns.get(tree.getNodeSource(callee))) |u_opt| fsi_opt=u_opt;} else if (tree.nodeTag(callee)==.field_access) {const lhs_n,const ftok=tree.nodeData(callee).node_and_token;if (tree.nodeTag(unwrapGrouped(tree,lhs_n))==.identifier) {var qbuf:[256]u8=undefined;
if (std.fmt.bufPrint(&qbuf, "{s}.{s}", .{ tree.getNodeSource(unwrapGrouped(tree, lhs_n)), tree.tokenSlice(ftok) })) |qk| {
fsi_opt=sem.qual_fns.get(qk);} else |_| {}}}if (fsi_opt) |fsi| {
if (!fsi.is_generic and fsi.ret_ty_str.len > 0 and std.mem.indexOfScalar(u8, fsi.ret_ty_str, '!') == null) {
return sem.canonType(fsi.ret_ty_str);
} else if (fsi.is_generic and fsi.ret_ty_str.len > 0 and std.mem.indexOfScalar(u8, fsi.ret_ty_str, '!') == null) {
const c_ret=sem.canonType(fsi.ret_ty_str);var is_tparam=false;for (fsi.params) |pm| {
if (std.mem.eql(u8, pm.ty_str, "type") and std.mem.eql(u8, pm.name, fsi.ret_ty_str)) is_tparam = true; }
if (!is_tparam and (isConcretePrimitiveType(c_ret) or z165(sem,c_ret))) {return c_ret;}
if (fsi.params.len >= 1 and std.mem.eql(u8, fsi.params[0].ty_str, "type") and std.mem.eql(u8, fsi.ret_ty_str, fsi.params[0].name) and fc.ast.params.len >= 1) {
const t_arg=sem.canonType(trimSrc(tree,fc.ast.params[0]));if (isConcretePrimitiveType(t_arg)) return t_arg;}}}return null;
}, .equal_equal, .bang_equal, .less_than, .less_or_equal, .greater_than, .greater_or_equal, .bool_and, .bool_or, .bool_not, => return "bool", .shl, .shl_sat, .shr => {
const lhs,_=tree.nodeData(node).node_and_node;return exactStaticType(sem,lhs,depth + 1);},.address_of=>{const sub=tree.nodeData(node).node;const sty=exactStaticType(sem,sub,depth + 1) orelse return null;if (z262(sty)) |sp| return sp;
if (std.mem.eql(u8, sty, "Protoent")) return "*Protoent";
if (std.mem.eql(u8, sty, "Servent")) return "*Servent";
return null;},.block,.block_semicolon,.block_two,.block_two_semicolon=>{const ftok=tree.firstToken(node);if (ftok + 1 < tree.tokens.len and tree.tokenTag(ftok)==.identifier and tree.tokenTag(ftok + 1)==.colon) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,node)) |stmts| {if (stmts.len>=1) {const last_s=stmts[stmts.len - 1];
if (tree.nodeTag(last_s) == .@"break") {
const brk_lbl,const brk_val_opt=tree.nodeData(last_s).opt_token_and_opt_node;if (brk_lbl.unwrap()) |ltok| {if (std.mem.eql(u8,tree.tokenSlice(ltok),tree.tokenSlice(ftok))) {if (brk_val_opt.unwrap()) |val_n| {return exactStaticType(sem,val_n,depth + 1);}}}}}}}return null;},.negation,.negation_wrap,.bit_not=>{const sub=tree.nodeData(node).node;return exactStaticType(sem,sub,depth + 1);},.add,.add_wrap,.add_sat,.sub,.sub_wrap,.sub_sat,.mul,.mul_wrap,.mul_sat,.div,.mod,.bit_and,.bit_or,.bit_xor,=> {const lhs,const rhs=tree.nodeData(node).node_and_node;const lt=exactStaticType(sem,lhs,depth + 1);const rt=exactStaticType(sem,rhs,depth + 1);if (lt!=null and rt!=null) {if (std.mem.eql(u8,lt.?,rt.?)) return lt.?;if (isStrictValueSubtype(rt.?,lt.?) or z210(rt.?,lt.?)) return lt.?;if (isStrictValueSubtype(lt.?,rt.?) or z210(lt.?,rt.?)) return rt.?;}if ((tag==.add or tag==.sub) and lt!=null and isManyItemPtrType(lt.?)) {return lt.?;}const lu=unwrapGrouped(tree,lhs);const ru=unwrapGrouped(tree,rhs);if (lt!=null and fitsNonNegComptimeIntInType(tree,ru,lt.?)) return lt.?;if (rt!=null and fitsNonNegComptimeIntInType(tree,lu,rt.?)) return rt.?;return null;
},.array_init_one,.array_init_one_comma,.array_init,.array_init_comma=>{var abuf:[2]Ast.Node.Index=undefined;if (tree.fullArrayInit(&abuf,node)) |fai| {if (fai.ast.type_expr.unwrap()) |te| {return sem.canonType(trimSrc(tree,te));}}return null;
}, .@"if", .if_simple => {
const fi=tree.fullIf(node) orelse return null;const else_n=fi.ast.else_expr.unwrap() orelse return null;const tt=exactStaticType(sem,fi.ast.then_expr,depth + 1);const et=exactStaticType(sem,else_n,depth + 1);if (tt!=null and et!=null) {if (std.mem.eql(u8,tt.?,et.?)) return tt.?;if (isStrictValueSubtype(et.?,tt.?) or z210(et.?,tt.?)) return tt.?;if (isStrictValueSubtype(tt.?,et.?) or z210(tt.?,et.?)) return et.?;}if (tt!=null and fitsNonNegComptimeIntInType(tree,unwrapGrouped(tree,else_n),tt.?)) return tt.?;if (et!=null and fitsNonNegComptimeIntInType(tree,unwrapGrouped(tree,fi.ast.then_expr),et.?)) return et.?;return null;},.struct_init_one,.struct_init_one_comma,.struct_init,.struct_init_comma,.struct_init_dot_two,.struct_init_dot_two_comma,.struct_init_dot,.struct_init_dot_comma,=> {var sbuf:[2]Ast.Node.Index=undefined;if (tree.fullStructInit(&sbuf,node)) |si| {if (si.ast.type_expr.unwrap()) |te| {const tname=sem.canonType(trimSrc(tree,te));if (tname.len > 0) return tname;}}return null;},else=>return null,}}fn z247(tree:*const Ast,parents:[]const u32,start_n:u32) u32 {var cur=start_n;while (parents[cur]!=0 and tree.nodeTag(@enumFromInt(parents[cur]))==.grouped_expression) {
cur=parents[cur];}return cur;}const SinkKind=enum {var_decl_typed,fn_return_exact,fn_return_errunion,assign_lhs_typed,array_subscript_usize,slice_bound_usize,intra_file_call_param,outer_as_branch,array_init_elem,switch_case_value,};const SinkInfo=struct {ty:[]const u8,kind:SinkKind,};fn z60(sem:*const SemanticIndex,expr_node:u32) ?SinkInfo {const tree=sem.tree;const parents=sem.parents;const outer=z247(tree,parents,expr_node);const p=parents[outer];if (p==0) return null;const pn:Ast.Node.Index=@enumFromInt(p);const ptag=tree.nodeTag(pn);if (tree.fullVarDecl(pn)) |vd| {if (vd.ast.init_node.unwrap()) |in_n| {if (@intFromEnum(in_n)==outer) {if (vd.ast.type_node.unwrap()) |tn| {return .{ .ty=sem.canonType(trimSrc(tree,tn)),.kind=.var_decl_typed};}}}return null;}switch (ptag) {
.@"return" => {
if (sem.enclosingFn(tree.firstToken(pn))) |fsi| {if (fsi.is_generic or fsi.ret_ty_str.len==0) return null;
if (std.mem.indexOfScalar(u8, fsi.ret_ty_str, '!') != null) {
return .{ .ty=sem.canonType(fsi.payload_ret_ty),.kind=.fn_return_errunion};}return .{ .ty=sem.canonType(fsi.ret_ty_str),.kind=.fn_return_exact};}return null;},.assign,.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_bit_and,.assign_bit_or,.assign_bit_xor,=> {const lhs,const rhs=tree.nodeData(pn).node_and_node;if (@intFromEnum(rhs)==outer) {if (exactStaticType(sem,lhs,0)) |lty| {return .{ .ty=lty,.kind=.assign_lhs_typed};}}return null;},.array_access=>{const idx_n=tree.nodeData(pn).node_and_node[1];if (@intFromEnum(idx_n)==outer) {
return .{ .ty = "usize", .kind = .array_subscript_usize }; }
return null;},.slice_open,.slice,.slice_sentinel=>{const sl=tree.fullSlice(pn) orelse return null;
if (@intFromEnum(sl.ast.start) == outer) return .{ .ty = "usize", .kind = .slice_bound_usize };
if (sl.ast.end.unwrap()) |en| {
if (@intFromEnum(en) == outer) return .{ .ty = "usize", .kind = .slice_bound_usize }; }
return null;},.call,.call_comma,.call_one,.call_one_comma=>{var cbuf:[1]Ast.Node.Index=undefined;const fc=tree.fullCall(&cbuf,pn) orelse return null;const callee=unwrapGrouped(tree,fc.ast.fn_expr);var fsi_opt:?FnScopeInfo=null;if (tree.nodeTag(callee)==.identifier) {if (sem.unique_fns.get(tree.getNodeSource(callee))) |u_opt| fsi_opt=u_opt;} else if (tree.nodeTag(callee)==.unwrap_optional) {const uo_sub,_=tree.nodeData(callee).node_and_token;const uo_u=unwrapGrouped(tree,uo_sub);if (tree.nodeTag(uo_u)==.identifier) {if (sem.resolveIdent(tree.firstToken(uo_u),tree.getNodeSource(uo_u))) |ri| {if (!ri.shadowed and ri.decl.ty_str.len > 0) {const fn_ty=sem.canonType(ri.decl.ty_str);for (fc.ast.params,0..) |arg_n,arg_i| {if (@intFromEnum(arg_n)==outer) {if (z71(fn_ty,arg_i)) |pty| {return .{ .ty=sem.canonType(pty),.kind=.intra_file_call_param};}}}}}}} else if (tree.nodeTag(callee)==.field_access) {const lhs_n,const ftok=tree.nodeData(callee).node_and_token;if (tree.nodeTag(unwrapGrouped(tree,lhs_n))==.identifier) {var qbuf:[256]u8=undefined;
if (std.fmt.bufPrint(&qbuf, "{s}.{s}", .{ tree.getNodeSource(unwrapGrouped(tree, lhs_n)), tree.tokenSlice(ftok) })) |qk| {
fsi_opt=sem.qual_fns.get(qk);} else |_| {}}}if (fsi_opt) |fsi| {for (fc.ast.params,0..) |arg_n,arg_i| {if (@intFromEnum(arg_n)==outer and arg_i < fsi.params.len) {const pty=fsi.params[arg_i].ty_str;
if (pty.len > 0 and !std.mem.eql(u8, pty, "type") and std.mem.indexOf(u8, pty, "anytype") == null) {
var is_tparam=false;for (fsi.params) |pm| {
if (std.mem.eql(u8, pm.ty_str, "type") and std.mem.eql(u8, pm.name, pty)) is_tparam = true; }
if (!is_tparam) {return .{ .ty=sem.canonType(pty),.kind=.intra_file_call_param};
} else if (fsi.params.len >= 2 and std.mem.eql(u8, fsi.params[0].ty_str, "type") and fc.ast.params.len >= 2 and std.mem.eql(u8, pty, fsi.params[0].name)) {
const t_arg=sem.canonType(trimSrc(tree,fc.ast.params[0]));if (isConcretePrimitiveType(t_arg)) {return .{ .ty=t_arg,.kind=.intra_file_call_param};}}}}}}return null;
}, .@"if", .if_simple => {
const fi=tree.fullIf(pn) orelse return null;const is_then=(@intFromEnum(fi.ast.then_expr)==outer);const is_else=if (fi.ast.else_expr.unwrap()) |ee| (@intFromEnum(ee)==outer) else false;if (is_then or is_else) {const outer_if=z247(tree,parents,p);const gp=parents[outer_if];if (gp!=0) {var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,@enumFromInt(gp))) |gbc| {
if (std.mem.eql(u8, gbc.name, "@as") and gbc.params.len == 2 and @intFromEnum(gbc.params[1]) == outer_if) {
return .{ .ty=sem.canonType(trimSrc(tree,gbc.params[0])),.kind=.outer_as_branch};}}}return z60(sem,p);}return null;},.array_init_one,.array_init_one_comma,.array_init_dot_two,.array_init_dot_two_comma,.array_init_dot,.array_init_dot_comma,.array_init,.array_init_comma,=> {var abuf:[2]Ast.Node.Index=undefined;const fai=tree.fullArrayInit(&abuf,pn) orelse return null;var is_elem=false;for (fai.ast.elements) |el| {if (@intFromEnum(el)==outer) {is_elem=true;break;}}if (!is_elem) return null;if (fai.ast.type_expr.unwrap()) |te| {const arr_ty=sem.canonType(trimSrc(tree,te));if (z72(arr_ty)) |elem_ty| {return .{ .ty=sem.canonType(elem_ty),.kind=.array_init_elem};}}if (z60(sem,p)) |psink| {if (z72(psink.ty)) |elem_ty| {return .{ .ty=sem.canonType(elem_ty),.kind=.array_init_elem};}}return null;},.switch_case_one,.switch_case_inline_one,.switch_case,.switch_case_inline=>{const sc=tree.fullSwitchCase(pn) orelse return null;for (sc.ast.values) |val_n| {if (@intFromEnum(val_n)==outer) {const sw_p=parents[p];if (sw_p!=0) {const swn:Ast.Node.Index=@enumFromInt(sw_p);
if (tree.nodeTag(swn) == .@"switch" or tree.nodeTag(swn) == .switch_comma) {
const cond_n=tree.nodeData(swn).node_and_extra[0];if (exactStaticType(sem,cond_n,0)) |cty| {
if (isAnyIntType(cty) or std.mem.eql(u8, cty, "bool")) {
return .{ .ty=cty,.kind=.switch_case_value};}}}}return null;}}if (@intFromEnum(sc.ast.target_expr)==outer) {const sw_p=parents[p];if (sw_p!=0) {const swn:Ast.Node.Index=@enumFromInt(sw_p);
if (tree.nodeTag(swn) == .@"switch" or tree.nodeTag(swn) == .switch_comma) {
const outer_sw=z247(tree,parents,sw_p);const gsp=parents[outer_sw];if (gsp!=0) {var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,@enumFromInt(gsp))) |gbc| {
if (std.mem.eql(u8, gbc.name, "@as") and gbc.params.len == 2 and @intFromEnum(gbc.params[1]) == outer_sw) {
return .{ .ty=sem.canonType(trimSrc(tree,gbc.params[0])),.kind=.outer_as_branch};}}}return z60(sem,sw_p);}}}return null;},else=>return null,}}fn z118(sem:*const SemanticIndex,raw_sib:Ast.Node.Index,expected_ty:[]const u8,depth:usize) bool {if (depth > 8) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_sib);if (exactStaticType(sem,u,0)) |sty| {return std.mem.eql(u8,sty,expected_ty) or (isUnsignedIntAtLeast2(expected_ty) and isUnsignedIntAtLeast2(sty) and isStrictValueSubtype(expected_ty,sty));}if (fitsNonNegComptimeIntInType(tree,u,expected_ty)) return true;if (z56(sem,u,0)) |cv| {if (z233(expected_ty)) |mv| {if (cv<=mv) return true;}}const tag=tree.nodeTag(u);if (tag==.bit_and or tag==.bit_or or tag==.bit_xor) {const l,const r=tree.nodeData(u).node_and_node;return z118(sem,l,expected_ty,depth + 1) and
z118(sem,r,expected_ty,depth + 1);}if (tag==.shl or tag==.shr) {const l,_=tree.nodeData(u).node_and_node;if (exactStaticType(sem,l,0)) |lty| {return std.mem.eql(u8,lty,expected_ty) or (isUnsignedIntAtLeast2(expected_ty) and isUnsignedIntAtLeast2(lty) and isStrictValueSubtype(expected_ty,lty));}const lu=unwrapGrouped(tree,l);if (tree.fullIf(lu)) |fi| {if (fi.ast.else_expr.unwrap()) |ee| {const t_ok=z118(sem,fi.ast.then_expr,expected_ty,depth + 1);const e_ok=z118(sem,ee,expected_ty,depth + 1);if (t_ok and e_ok) return true;}}}return false;}fn hasShiftSinkAnchorOfType(sem:*const SemanticIndex,start_node:u32,expected_ty:[]const u8) bool {if (expected_ty.len==0) return false;const tree=sem.tree;const parents=sem.parents;var cur=start_node;var depth:usize=0;while (depth < 8) :(depth += 1) {if (z60(sem,cur)) |sink| {if (sink.kind!=.outer_as_branch and isAnyIntType(sink.ty)) {return std.mem.eql(u8,sink.ty,expected_ty);}}const outer=z247(tree,parents,cur);const p=parents[outer];if (p==0) return false;const pn:Ast.Node.Index=@enumFromInt(p);const ptag=tree.nodeTag(pn);switch (ptag) {.bit_and,.bit_or,.bit_xor=>{const plhs,const prhs=tree.nodeData(pn).node_and_node;
const sib=if (@intFromEnum(plhs)==outer) prhs else plhs;if (!z118(sem,sib,expected_ty,0)) return false;cur=p;},else=>return false,}}return false;}fn hasAncestorSinkOfType(sem:*const SemanticIndex,start_node:u32,expected_ty:[]const u8) bool {if (expected_ty.len==0) return false;const tree=sem.tree;const parents=sem.parents;var cur=start_node;var depth:usize=0;while (depth < 8) :(depth += 1) {if (z60(sem,cur)) |sink| {if (sink.kind!=.outer_as_branch and isAnyIntType(sink.ty)) {return std.mem.eql(u8,sink.ty,expected_ty);}}const outer=z247(tree,parents,cur);const p=parents[outer];if (p==0) return false;const pn:Ast.Node.Index=@enumFromInt(p);const ptag=tree.nodeTag(pn);switch (ptag) {.bit_and,.bit_or,.bit_xor=>{const plhs,const prhs=tree.nodeData(pn).node_and_node;const sib=if (@intFromEnum(plhs)==outer) prhs else plhs;if (!z118(sem,sib,expected_ty,0)) return false;cur=p;},.add_wrap,.sub_wrap=>{const plhs,const prhs=tree.nodeData(pn).node_and_node;const sib=if (@intFromEnum(plhs)==outer) prhs else plhs;const sty=exactStaticType(sem,sib,0) orelse return false;if (!std.mem.eql(u8,sty,expected_ty)) return false;cur=p;},else=>return false,}}return false;}const BoolExtract=struct {
expr_str:[]const u8,eliminates_smell:bool,};fn z261(alloc:Allocator,tree:*const Ast,raw_b:Ast.Node.Index) ![]const u8 {const b=unwrapGrouped(tree,raw_b);if (tree.nodeTag(b)==.bool_not) {const inner=unwrapGrouped(tree,tree.nodeData(b).node);return safeExprStr(alloc,tree,inner);}if (tree.nodeTag(b)==.equal_equal) {const l,const r=tree.nodeData(b).node_and_node;
return std.fmt.allocPrint(alloc, "({s} != {s})", .{ try safeExprStr(alloc, tree, l), try safeExprStr(alloc, tree, r) }); }
if (tree.nodeTag(b)==.bang_equal) {const l,const r=tree.nodeData(b).node_and_node;
return std.fmt.allocPrint(alloc, "({s} == {s})", .{ try safeExprStr(alloc, tree, l), try safeExprStr(alloc, tree, r) }); }
return std.fmt.allocPrint(alloc, "!{s}", .{try safeExprStr(alloc, tree, b)}); }
fn z13(alloc:Allocator,tree:*const Ast,raw_b:Ast.Node.Index) ![]const u8 {const b=unwrapGrouped(tree,raw_b);if (tree.nodeTag(b)==.bool_not) {const n1=unwrapGrouped(tree,tree.nodeData(b).node);if (tree.nodeTag(n1)==.bool_not) {const n2=unwrapGrouped(tree,tree.nodeData(n1).node);return safeExprStr(alloc,tree,n2);}}return safeExprStr(alloc,tree,b);}fn z4(alloc:Allocator,sem:*const SemanticIndex,raw_node:Ast.Node.Index,depth:usize,) !?BoolExtract {if (depth > 8) return null;const tree=sem.tree;const node=unwrapGrouped(tree,raw_node);const tag=tree.nodeTag(node);switch (tag) {.number_literal=>{const v=parseNonNegIntOrCharLit(trimSrc(tree,node)) orelse return null;
if (v == 0) return .{ .expr_str = "false", .eliminates_smell = false };
if (v == 1) return .{ .expr_str = "true", .eliminates_smell = false };
return null;},.identifier=>{const s=tree.getNodeSource(node);
if (std.mem.eql(u8, s, "@\"true\"") and sem.quoted_true_zero_one == true) {
return .{ .expr_str = "true", .eliminates_smell = true }; }
if (std.mem.eql(u8, s, "@\"false\"") and sem.quoted_false_zero_one == false) {
return .{ .expr_str = "false", .eliminates_smell = true }; }
return null;},.builtin_call,.builtin_call_comma,.builtin_call_two,.builtin_call_two_comma=>{var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,node) orelse return null;
if (std.mem.eql(u8, bc.name, "@intFromBool") and bc.params.len == 1) {
return .{.expr_str=try z13(alloc,tree,bc.params[0]),.eliminates_smell=true,};}
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
const ty=sem.canonType(trimSrc(tree,bc.params[0]));if (!isAnyIntType(ty)) return null;if (try z4(alloc,sem,bc.params[1],depth + 1)) |sub| {return .{ .expr_str=sub.expr_str,.eliminates_smell=true};}return null;}
if ((std.mem.eql(u8, bc.name, "@intCast") or std.mem.eql(u8, bc.name, "@bitCast") or std.mem.eql(u8, bc.name, "@truncate")) and bc.params.len == 1) {
if (try z4(alloc,sem,bc.params[0],depth + 1)) |sub| {return .{ .expr_str=sub.expr_str,.eliminates_smell=true};}return null;}return null;
}, .@"if", .if_simple => {
const fi=tree.fullIf(node) orelse return null;const else_n=fi.ast.else_expr.unwrap() orelse return null;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);
if (std.mem.eql(u8, trimSrc(tree, cond_u), "false")) {
if (try z4(alloc,sem,else_n,depth + 1)) |sub| {return .{ .expr_str=sub.expr_str,.eliminates_smell=true};}return null;}const b_then=(try z4(alloc,sem,fi.ast.then_expr,depth + 1)) orelse return null;const b_else=(try z4(alloc,sem,else_n,depth + 1)) orelse return null;if (!b_then.eliminates_smell and !b_else.eliminates_smell) return null;return .{
.expr_str = try std.fmt.allocPrint(alloc, "(if ({s}) {s} else {s})", .{
trimSrc(tree,fi.ast.cond_expr),b_then.expr_str,b_else.expr_str,}),.eliminates_smell=true,};},else=>return null,}}fn z217(sem:*const SemanticIndex,raw_node:Ast.Node.Index) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (tree.nodeTag(u)==.number_literal) {if (parseNonNegIntOrCharLit(trimSrc(tree,u))) |v| return v==0;}var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,u)) |bc| {
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
if (isAnyIntType(sem.canonType(trimSrc(tree,bc.params[0])))) {return z217(sem,bc.params[1]);}}}return false;}fn z117(prev_tag:std.zig.Token.Tag) bool {return switch (prev_tag) {.identifier,.number_literal,.char_literal,.r_paren,.r_bracket,.r_brace,.question_mark=>true,else=>false,};}fn hasAnyIdentRefInTokenRange(tree:*const Ast,start_tok:u32,end_tok:u32,ident:[]const u8) bool {const total:u32=@intCast(tree.tokens.len);var t=start_tok;while (t<=end_tok and t < total) :(t += 1) {if (tree.tokenTag(t)==.identifier and std.mem.eql(u8,tree.tokenSlice(t),ident)) {if (t > 0 and tree.tokenTag(t - 1)==.period) continue;return true;}}return false;}fn z144(tree:*const Ast,start_tok:u32,end_tok:u32,ident:[]const u8) bool {const total:u32=@intCast(tree.tokens.len);var t=start_tok;while (t<=end_tok and t < total) :(t += 1) {if (tree.tokenTag(t)!=.identifier or !std.mem.eql(u8,tree.tokenSlice(t),ident)) continue;if (t > 0 and tree.tokenTag(t - 1)==.period) continue;if (t > 0 and tree.tokenTag(t - 1)==.ampersand) {if (t < 2 or !z117(tree.tokenTag(t - 2))) return true;}if (t + 1 < total) {switch (tree.tokenTag(t + 1)) {
.equal,.plus_equal,.plus_percent_equal,.plus_pipe_equal,.minus_equal,.minus_percent_equal,.minus_pipe_equal,.asterisk_equal,.asterisk_percent_equal,.asterisk_pipe_equal,.slash_equal,.percent_equal,.angle_bracket_angle_bracket_left_equal,.angle_bracket_angle_bracket_left_pipe_equal,.angle_bracket_angle_bracket_right_equal,.ampersand_equal,.caret_equal,.pipe_equal,=> return true,else=>{},}}}return false;}fn z109(ty:[]const u8) bool {
if (std.mem.eql(u8, ty, "usize")) return true;
if (ty.len >= 2 and ty[0] == 'u') {
const bits=std.fmt.parseInt(u32,ty[1..],10) catch return false;return bits>=1 and bits<=32;}return false;}fn z161(ty:[]const u8) ?u32 {
if (ty.len >= 2 and ty[0] == 'u') {
const bits=std.fmt.parseInt(u32,ty[1..],10) catch return null;if (bits>=1 and bits<=32) return bits;}return null;}fn z281(sem:*const SemanticIndex,loop_first_tok:u32,ivar:[]const u8,bound_raw:Ast.Node.Index,narrow_bits_opt:?u32) ?struct {is_literal:bool,lit_val:u128,bound_str:[]const u8,bound_kind:[]const u8,bound_type:[]const u8,} {const tree=sem.tree;const bu=unwrapGrouped(tree,bound_raw);const bstr=trimSrc(tree,bu);if (tree.nodeTag(bu)==.number_literal) {const lv=parseNonNegIntOrCharLit(bstr) orelse return null;
return .{ .is_literal = true, .lit_val = lv, .bound_str = bstr, .bound_kind = "literal", .bound_type = "literal" }; }
if (tree.nodeTag(bu) != .identifier) return null; // 0 `.` fields, 0 pointer derefs, 0 compound exprs!
if (std.mem.eql(u8,bstr,ivar)) return null;const ri=sem.resolveIdent(loop_first_tok,bstr) orelse return null;
if (ri.shadowed or !ri.decl.is_const) return null; // 0 `var`s, 0 shadow traps!
const bkind: []const u8 = if (ri.is_param) "param" else "const";
const bty=sem.canonType(ri.decl.ty_str);if (bty.len==0) {if (parseNonNegIntOrCharLit(ri.decl.init_str)) |lv| {const max_allowed:u128=if (narrow_bits_opt) |nb|
(if (nb==32) std.math.maxInt(u32) else (@as(u128,1) << @intCast(nb)) - 1)
else
std.math.maxInt(u32);if (lv<=max_allowed) {
return .{ .is_literal = false, .lit_val = 0, .bound_str = bstr, .bound_kind = bkind, .bound_type = "untyped_const_int" }; } }
return null;}if (narrow_bits_opt) |nb| {const b_bits=z161(bty) orelse return null;if (b_bits > nb) return null;return .{ .is_literal=false,.lit_val=0,.bound_str=bstr,.bound_kind=bkind,.bound_type=bty};}if (!z109(bty)) return null;return .{ .is_literal=false,.lit_val=0,.bound_str=bstr,.bound_kind=bkind,.bound_type=bty};}fn renderAppliedSpanEdits(gpa:Allocator,src:[]const u8,edits:[]SpanEdit) !?[:0]u8 {if (edits.len==0) return null;std.mem.sort(SpanEdit,edits,{},z263);var disjoint:std.ArrayListUnmanaged(SpanEdit)=.empty;defer disjoint.deinit(gpa);var last_end:usize=0;for (edits) |ed| {if (ed.start>=last_end and ed.end>=ed.start and ed.end<=src.len) {try disjoint.append(gpa,ed);last_end=ed.end;}}if (disjoint.items.len==0) return null;var buf:std.ArrayListUnmanaged(u8)=.empty;defer buf.deinit(gpa);try buf.ensureTotalCapacity(gpa,src.len + 64);var cur:usize=0;for (disjoint.items) |ed| {try buf.appendSlice(gpa,src[cur..ed.start]);try buf.appendSlice(gpa,ed.replacement);cur=ed.end;}try buf.appendSlice(gpa,src[cur..]);const raw_z=try buf.toOwnedSliceSentinel(gpa,0);defer gpa.free(raw_z);var parsed=try Ast.parse(gpa,raw_z,.{ .mode=.zig});defer parsed.deinit(gpa);
if (parsed.errors.len!=0) return null;const fmt_b=try parsed.renderAlloc(gpa);defer gpa.free(fmt_b);
if (src.len > 0 and src[0] == '\n' and (fmt_b.len == 0 or fmt_b[0] != '\n')) {
const out_z=try gpa.allocSentinel(u8,fmt_b.len + 1,0);
out_z[0] = '\n';
@memcpy(out_z[1..],fmt_b);return out_z;}return try gpa.dupeSentinel(u8,fmt_b,0);}pub const LoopSiteEntry=struct {doc_idx:usize,file:[]const u8,rule_id:[]const u8,ivar:[]const u8,counter_type:[]const u8,bound_expr:[]const u8,bound_kind:[]const u8,bound_type:[]const u8,lo:[]const u8,hi_emitted:[]const u8,};pub const Fa1SiteEntry=struct {doc_idx:usize,file:[]const u8,as_type:[]const u8,type_class:[]const u8,parent_tag:[]const u8,operand_tag:[]const u8,};pub const Fa6bSiteEntry=struct {doc_idx:usize,file:[]const u8,operator:[]const u8,ast_tag:[]const u8,wide_type:[]const u8,narrow_unsigned_type:[]const u8,shape:[]const u8,};pub const Fa7BridgeSiteEntry=struct {doc_idx:usize,file:[]const u8,outer_as_type:[]const u8,inner_as_type:[]const u8,operand_type:[]const u8,parent_tag:[]const u8,};pub const Fa9SiteEntry=struct {doc_idx:usize,file:[]const u8,kind:[]const u8,subrule:[]const u8,sink_or_target_type:[]const u8,operand_type:[]const u8,sink_kind:[]const u8,};pub const Fa3bSiteEntry=struct {doc_idx:usize,file:[]const u8,as_type:[]const u8,sink_type:[]const u8,sink_kind:[]const u8,is_negated_literal:bool,inner_tag:[]const u8,};pub const SiteLedger=struct {
alloc: Allocator, cur_doc_idx: usize = 0, cur_file: []const u8 = "", loop_sites: std.ArrayListUnmanaged(LoopSiteEntry) = .empty, fa1_sites: std.ArrayListUnmanaged(Fa1SiteEntry) = .empty, fa6b_sites: std.ArrayListUnmanaged(Fa6bSiteEntry) = .empty, fa7_bridge_sites: std.ArrayListUnmanaged(Fa7BridgeSiteEntry) = .empty, fa9_truncate_sites: std.ArrayListUnmanaged(Fa9SiteEntry) = .empty, fa9_bitcast_sites: std.ArrayListUnmanaged(Fa9SiteEntry) = .empty, fa3b_sink_sites: std.ArrayListUnmanaged(Fa3bSiteEntry) = .empty, };
pub var g_site_ledger:?*SiteLedger=null;fn applyFrontierBLoopsPass(gpa:Allocator,current:*[:0]u8,cur_audit:*audit.AuditSummary,mask:RuleMask,rstats:*RuleStats,) !bool {if (!mask.has(.FB1_narrow_uint_subscript_for) and !mask.has(.FB2_usize_braceless_scoped_ansi_c_for)) return false;var arena=std.heap.ArenaAllocator.init(gpa);defer arena.deinit();const a=arena.allocator();var tree=try Ast.parse(a,current.*,.{ .mode=.zig});if (tree.errors.len!=0) return false;const sem=try buildSemanticIndex(a,&tree);var edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var local_loops:std.ArrayListUnmanaged(LoopSiteEntry)=.empty;var pending_n04_saves:usize=0;var pending_n03_saves:usize=0;var bni:u32=1;while (bni < tree.nodes.len) :(bni += 1) {const blk_node:Ast.Node.Index=@enumFromInt(bni);var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,blk_node) orelse continue;if (stmts.len==0) continue;var decl_scope_last_tok=tree.lastToken(blk_node);var si:usize=0;while (si < stmts.len) :(si += 1) {var decl_stmt:Ast.Node.Index=.root;var wh_stmt:Ast.Node.Index=.root;var replace_span:Span=.{ .start=0,.end=0};var extra_delete_span:?Span=null;
var ivar: []const u8 = "";
var counter_ty: []const u8 = "";
var lo_val:u128=0;
var lo_str: []const u8 = "";
if (si + 1 < stmts.len) {if (tree.fullVarDecl(stmts[si])) |vd| {if (tree.tokenTag(vd.ast.mut_token)==.keyword_var and tree.fullWhile(stmts[si + 1])!=null) {const ntok=vd.ast.mut_token + 1;if (tree.tokenTag(ntok)==.identifier) {if (vd.ast.type_node.unwrap()) |tn| {if (vd.ast.init_node.unwrap()) |in_n| {var u_in=unwrapGrouped(&tree,in_n);var bbuf_in:[2]Ast.Node.Index=undefined;if (z283(&tree,&bbuf_in,u_in)) |bci| {
if (std.mem.eql(u8, bci.name, "@as") and bci.params.len == 2) {
u_in=unwrapGrouped(&tree,bci.params[1]);}}if (tree.nodeTag(u_in)==.number_literal) {if (parseNonNegIntOrCharLit(trimSrc(&tree,u_in))) |lv| {decl_stmt=stmts[si];wh_stmt=stmts[si + 1];ivar=tree.tokenSlice(ntok);counter_ty=sem.canonType(trimSrc(&tree,tn));lo_val=lv;lo_str=trimSrc(&tree,u_in);const s0_sp=nodeSpan(&tree,stmts[si]);const s1_sp=nodeSpan(&tree,stmts[si + 1]);replace_span=.{ .start=s0_sp.start,.end=s1_sp.end};}}}}}}}}if (wh_stmt==.root) {var sub_sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sub_sbuf,stmts[si])) |sub_stmts| {if (sub_stmts.len==2 and tree.nodeTag(sub_stmts[0])==.assign and tree.fullWhile(sub_stmts[1])!=null) {const a_lhs,const a_rhs=tree.nodeData(sub_stmts[0]).node_and_node;const u_rhs=unwrapGrouped(&tree,a_rhs);if (tree.nodeTag(a_lhs)==.identifier and tree.nodeTag(u_rhs)==.number_literal) {const cand_ivar=tree.getNodeSource(a_lhs);if (parseNonNegIntOrCharLit(trimSrc(&tree,u_rhs))) |lv| {var cur_search_blk:u32=bni;while (cur_search_blk!=0 and wh_stmt==.root) :(cur_search_blk=sem.parents[cur_search_blk]) {const cs_node:Ast.Node.Index=@enumFromInt(cur_search_blk);if (tree.nodeTag(cs_node)==.fn_decl) break;var cs_buf:[2]Ast.Node.Index=undefined;
if (tree.blockStatements(&cs_buf,cs_node)) |cs_stmts| {const sub_first_tok=tree.firstToken(stmts[si]);for (cs_stmts) |cand_decl_n| {if (tree.firstToken(cand_decl_n)>=sub_first_tok) break;if (tree.fullVarDecl(cand_decl_n)) |pvd| {const ntok=pvd.ast.mut_token + 1;if (tree.tokenTag(pvd.ast.mut_token)==.keyword_var and tree.tokenTag(ntok)==.identifier and std.mem.eql(u8,tree.tokenSlice(ntok),cand_ivar)) {if (pvd.ast.type_node.unwrap()) |ptn| {const after_decl=tree.lastToken(cand_decl_n) + 1;const before_sub=tree.firstToken(stmts[si]);if (before_sub > after_decl and !hasAnyIdentRefInTokenRange(&tree,after_decl,before_sub - 1,cand_ivar)) {const decl_last_t=tree.lastToken(cand_decl_n);if (decl_last_t + 1 < tree.tokens.len and tree.tokenTag(decl_last_t + 1)==.semicolon) {decl_stmt=cand_decl_n;wh_stmt=sub_stmts[1];ivar=cand_ivar;counter_ty=sem.canonType(trimSrc(&tree,ptn));lo_val=lv;lo_str=trimSrc(&tree,u_rhs);decl_scope_last_tok=tree.lastToken(cs_node);extra_delete_span=.{.start=tree.tokenStart(tree.firstToken(cand_decl_n)),.end=z272(&tree,decl_last_t + 1).end,};replace_span=nodeSpan(&tree,stmts[si]);}}}break;}}}}}}}}}}if (wh_stmt==.root) continue;
const is_usize = std.mem.eql(u8, counter_ty, "usize");
const is_signed_narrow = std.mem.eql(u8, counter_ty, "i32") or std.mem.eql(u8, counter_ty, "i16") or std.mem.eql(u8, counter_ty, "i8");
const narrow_bits_opt:?u32=if (is_usize) null
else if (std.mem.eql(u8, counter_ty, "i32")) 31
else if (std.mem.eql(u8, counter_ty, "i16")) 15
else if (std.mem.eql(u8, counter_ty, "i8")) 7
else z161(counter_ty);if (!is_usize and narrow_bits_opt==null) continue;const rule_id:RuleId=if (is_usize) .FB2_usize_braceless_scoped_ansi_c_for else .FB1_narrow_uint_subscript_for;if (!mask.has(rule_id)) continue;const wh=tree.fullWhile(wh_stmt) orelse continue;if (wh.label_token!=null or wh.ast.else_expr!=.none or wh.payload_token!=null) continue;const cont_n=wh.ast.cont_expr.unwrap() orelse continue;const cont_tag=tree.nodeTag(cont_n);if (cont_tag!=.assign_add and cont_tag!=.assign_add_wrap) continue;const c_lhs,const c_rhs=tree.nodeData(cont_n).node_and_node;if (tree.nodeTag(c_lhs)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(c_lhs),ivar)) continue;
if (!std.mem.eql(u8, trimSrc(&tree, c_rhs), "1")) continue;
const cond_u=unwrapGrouped(&tree,wh.ast.cond_expr);const cond_tag=tree.nodeTag(cond_u);if (cond_tag!=.less_than and cond_tag!=.less_or_equal) continue;const lt_lhs,const lt_rhs=tree.nodeData(cond_u).node_and_node;const lt_lhs_u=unwrapGrouped(&tree,lt_lhs);if (tree.nodeTag(lt_lhs_u)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(lt_lhs_u),ivar)) continue;const binfo=z281(&sem,tree.firstToken(wh_stmt),ivar,lt_rhs,narrow_bits_opt) orelse continue;if (is_signed_narrow and (!binfo.is_literal or lo_val!=0 or cont_tag!=.assign_add)) continue;if (cond_tag==.less_or_equal and !binfo.is_literal) continue;var hi_val:u128=binfo.lit_val;if (cond_tag==.less_or_equal) {if (narrow_bits_opt) |nb| {const max_nb:u128=if (nb==32) std.math.maxInt(u32) else (@as(u128,1) << @intCast(nb)) - 1;
if (hi_val >= max_nb) continue; // `i += 1` at `i == maxInt` would have overflowed/wrapped!
} else if (hi_val>=std.math.maxInt(u32)) {continue;}hi_val += 1;} else if (binfo.is_literal) {if (narrow_bits_opt) |nb| {const max_nb:u128=if (nb==32) std.math.maxInt(u32) else (@as(u128,1) << @intCast(nb)) - 1;if (hi_val > max_nb) continue;}}if (lo_val!=0) {if (!binfo.is_literal or lo_val > hi_val) continue;}const body_first=tree.firstToken(wh.ast.then_expr);const body_last=tree.lastToken(wh.ast.then_expr);if (z144(&tree,body_first,body_last,ivar)) continue;const after_loop_tok=if (extra_delete_span!=null)
tree.lastToken(stmts[si]) + 1
else
tree.lastToken(wh_stmt) + 1;if (after_loop_tok < decl_scope_last_tok and hasAnyIdentRefInTokenRange(&tree,after_loop_tok,decl_scope_last_tok - 1,ivar)) continue;var body_uses:usize=0;var sub_edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var local_n04_saves:usize=0;var local_n03_saves:usize=0;var narrow_ok=true;var uni:u32=1;while (uni < tree.nodes.len) :(uni += 1) {const un:Ast.Node.Index=@enumFromInt(uni);if (tree.nodeTag(un)!=.identifier) continue;const uf=tree.firstToken(un);if (uf < body_first or uf > body_last) continue;if (!std.mem.eql(u8,tree.getNodeSource(un),ivar)) continue;if (uf > 0 and tree.tokenTag(uf - 1)==.period) continue;body_uses += 1;var cur_u=uni;var n04_c:usize=0;var n03_c:usize=0;while (sem.parents[cur_u]!=0) {const pu=sem.parents[cur_u];const pun:Ast.Node.Index=@enumFromInt(pu);if (tree.nodeTag(pun)==.grouped_expression) {cur_u=pu;continue;}var ubb:[2]Ast.Node.Index=undefined;if (z283(&tree,&ubb,pun)) |ubc| {
if (std.mem.eql(u8, ubc.name, "@intCast") and ubc.params.len == 1 and @intFromEnum(ubc.params[0]) == cur_u) {
n03_c += 1;cur_u=pu;continue;}
if (std.mem.eql(u8, ubc.name, "@bitCast") and ubc.params.len == 1 and @intFromEnum(ubc.params[0]) == cur_u) {
n04_c += 1;cur_u=pu;continue;}
if (std.mem.eql(u8, ubc.name, "@as") and ubc.params.len == 2 and @intFromEnum(ubc.params[1]) == cur_u and (std.mem.eql(u8, sem.canonType(trimSrc(&tree, ubc.params[0])), "usize") or std.mem.eql(u8, sem.canonType(trimSrc(&tree, ubc.params[0])), "isize"))) {
n04_c += 1;cur_u=pu;continue;}}break;}const top_u=sem.parents[cur_u];var is_arr_idx=false;if (top_u!=0) {const tun:Ast.Node.Index=@enumFromInt(top_u);if (tree.nodeTag(tun)==.array_access) {const idx_sub=tree.nodeData(tun).node_and_node[1];if (@intFromEnum(idx_sub)==cur_u) {is_arr_idx=true;if (n04_c + n03_c > 0) {const sp_idx=nodeSpan(&tree,idx_sub);try sub_edits.append(a,.{ .start=sp_idx.start,.end=sp_idx.end,.replacement=ivar,.rule_id=rule_id});local_n04_saves += n04_c;local_n03_saves += n03_c;}}}}if (!is_usize and !is_arr_idx) {narrow_ok=false;break;}}if (!narrow_ok) continue;if (body_uses > 0 and sem.hasOuterActiveIdent(tree.firstToken(wh_stmt),ivar,@intFromEnum(decl_stmt))) {continue;}const body_sp=nodeSpan(&tree,wh.ast.then_expr);var body_buf:std.ArrayListUnmanaged(u8)=.empty;std.mem.sort(SpanEdit,sub_edits.items,{},z263);var bcur:usize=body_sp.start;for (sub_edits.items) |sed| {if (sed.start>=bcur and sed.end<=body_sp.end) {try body_buf.appendSlice(a,current.*[bcur..sed.start]);try body_buf.appendSlice(a,sed.replacement);bcur=sed.end;}}try body_buf.appendSlice(a,current.*[bcur..body_sp.end]);const hi_emit=if (cond_tag==.less_or_equal)
try std.fmt.allocPrint(a, "{d}", .{hi_val})
else
binfo.bound_str;
const cap_str = if (body_uses > 0) ivar else "_";
const body_tag=tree.nodeTag(wh.ast.then_expr);const is_block_body=(body_tag==.block or body_tag==.block_semicolon or body_tag==.block_two or body_tag==.block_two_semicolon);
var repl_for: []const u8 = "";
if (extra_delete_span!=null and !is_block_body) {
repl_for = try std.fmt.allocPrint(a, "for ({s}..{s}) |{s}| {s};", .{ lo_str, hi_emit, cap_str, body_buf.items });
} else {
repl_for = try std.fmt.allocPrint(a, "for ({s}..{s}) |{s}| {s}", .{ lo_str, hi_emit, cap_str, body_buf.items }); }
if (extra_delete_span) |eds| {
try edits.append(a, .{ .start = eds.start, .end = eds.end, .replacement = "", .rule_id = rule_id }); }
try edits.append(a,.{ .start=replace_span.start,.end=replace_span.end,.replacement=repl_for,.rule_id=rule_id});if (g_site_ledger) |led| {try local_loops.append(a,.{.doc_idx=led.cur_doc_idx,.file=led.cur_file,.rule_id=try led.alloc.dupe(u8,rule_id.name()),.ivar=try led.alloc.dupe(u8,ivar),.counter_type=try led.alloc.dupe(u8,counter_ty),.bound_expr=try led.alloc.dupe(u8,binfo.bound_str),.bound_kind=try led.alloc.dupe(u8,binfo.bound_kind),.bound_type=try led.alloc.dupe(u8,binfo.bound_type),.lo=try led.alloc.dupe(u8,lo_str),.hi_emitted=try led.alloc.dupe(u8,hi_emit),});}rstats.sites_applied[@intFromEnum(rule_id)] += 1;pending_n04_saves += local_n04_saves;pending_n03_saves += local_n03_saves;if (extra_delete_span==null) si += 1;}}if (edits.items.len==0) return false;if (try renderAppliedSpanEdits(gpa,current.*,edits.items)) |cand_z| {const cand_audit=try audit.auditSource(gpa,cand_z);if ((!cur_audit.passesHardZeroGates() or cand_audit.passesHardZeroGates()) and cand_audit.paretoImproves(cur_audit.*,cand_z.len,current.*.len)) {gpa.free(current.*);current.*=cand_z;cur_audit.*=cand_audit;rstats.fb1_subscript_cast_saves_n04 += pending_n04_saves;
rstats.fb1_subscript_cast_saves_n03 += pending_n03_saves;if (g_site_ledger) |led| {try led.loop_sites.appendSlice(led.alloc,local_loops.items);}return true;}gpa.free(cand_z);}return false;}fn applyBoolRoundtripPass(gpa:Allocator,current:*[:0]u8,cur_audit:*audit.AuditSummary,mask:RuleMask,rstats:*RuleStats,) !bool {if (!mask.has(.FA5_bool_roundtrip_and_macro_peel)) return false;var arena=std.heap.ArenaAllocator.init(gpa);defer arena.deinit();const a=arena.allocator();var tree=try Ast.parse(a,current.*,.{ .mode=.zig});if (tree.errors.len!=0) return false;const sem=try buildSemanticIndex(a,&tree);var edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var loc_eq_ne:usize=0;var loc_wrap:usize=0;var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);const tag=tree.nodeTag(node);if (tag==.equal_equal or tag==.bang_equal) {const lhs,const rhs=tree.nodeData(node).node_and_node;if (z217(&sem,rhs)) {if (try z4(a,&sem,lhs,0)) |be| {if (be.eliminates_smell) {const sp=nodeSpan(&tree,node);const repl=if (tag==.bang_equal)
try std.fmt.allocPrint(a, "({s})", .{be.expr_str})
else
try std.fmt.allocPrint(a, "(!({s}))", .{be.expr_str});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA5_bool_roundtrip_and_macro_peel});loc_eq_ne += 1;continue;}}} else if (z217(&sem,lhs)) {if (try z4(a,&sem,rhs,0)) |be| {if (be.eliminates_smell) {const sp=nodeSpan(&tree,node);const repl=if (tag==.bang_equal)
try std.fmt.allocPrint(a, "({s})", .{be.expr_str})
else
try std.fmt.allocPrint(a, "(!({s}))", .{be.expr_str});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA5_bool_roundtrip_and_macro_peel});loc_eq_ne += 1;continue;}}} else {const bl_opt=try z4(a,&sem,lhs,0);const br_opt=try z4(a,&sem,rhs,0);if (bl_opt!=null and br_opt!=null and (bl_opt.?.eliminates_smell or br_opt.?.eliminates_smell)) {const sp=nodeSpan(&tree,node);
const op_s = if (tag == .equal_equal) "==" else "!=";
const repl = try std.fmt.allocPrint(a, "({s} {s} {s})", .{ bl_opt.?.expr_str, op_s, br_opt.?.expr_str });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA5_bool_roundtrip_and_macro_peel});loc_eq_ne += 1;continue;}}}var bbuf:[2]Ast.Node.Index=undefined;if (z283(&tree,&bbuf,node)) |bc| {
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
const out_ty=sem.canonType(trimSrc(&tree,bc.params[0]));if (isUnsignedIntAtLeast2(out_ty)) {const p1=unwrapGrouped(&tree,bc.params[1]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if ((std.mem.eql(u8, bc1.name, "@bitCast") or std.mem.eql(u8, bc1.name, "@intCast")) and bc1.params.len == 1) {
const p2=unwrapGrouped(&tree,bc1.params[0]);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {
if (std.mem.eql(u8, bc2.name, "@intFromBool") and bc2.params.len == 1) {
const clean_b=try z13(a,&tree,bc2.params[0]);const sink_opt=z60(&sem,ni);const sp=nodeSpan(&tree,node);const repl=if (sink_opt!=null and std.mem.eql(u8,sink_opt.?.ty,out_ty))
try std.fmt.allocPrint(a, "@intFromBool({s})", .{clean_b})
else
try std.fmt.allocPrint(a, "@as({s}, @intFromBool({s}))", .{ trimSrc(&tree, bc.params[0]), clean_b });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA5_bool_roundtrip_and_macro_peel});loc_wrap += 1;continue;}
if (std.mem.eql(u8, bc2.name, "@as") and bc2.params.len == 2 and isAnyIntType(sem.canonType(trimSrc(&tree, bc2.params[0])))) {
const p3=unwrapGrouped(&tree,bc2.params[1]);var b3:[2]Ast.Node.Index=undefined;if (z283(&tree,&b3,p3)) |bc3| {
if (std.mem.eql(u8, bc3.name, "@intFromBool") and bc3.params.len == 1) {
const clean_b=try z13(a,&tree,bc3.params[0]);const sink_opt=z60(&sem,ni);const sp=nodeSpan(&tree,node);const repl=if (sink_opt!=null and std.mem.eql(u8,sink_opt.?.ty,out_ty))
try std.fmt.allocPrint(a, "@intFromBool({s})", .{clean_b})
else
try std.fmt.allocPrint(a, "@as({s}, @intFromBool({s}))", .{ trimSrc(&tree, bc.params[0]), clean_b });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA5_bool_roundtrip_and_macro_peel});loc_wrap += 1;continue;}}}}}}}
} else if ((std.mem.eql(u8, bc.name, "@intCast") or std.mem.eql(u8, bc.name, "@bitCast")) and bc.params.len == 1) {
if (z60(&sem,ni)) |sink| {if (isAnyIntType(sink.ty)) {if (try z4(a,&sem,bc.params[0],0)) |be| {
if (be.eliminates_smell and !std.mem.eql(u8, be.expr_str, "true") and !std.mem.eql(u8, be.expr_str, "false")) {
const sp=nodeSpan(&tree,node);
const repl = try std.fmt.allocPrint(a, "@intFromBool({s})", .{be.expr_str});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA5_bool_roundtrip_and_macro_peel});loc_wrap += 1;continue;}}const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;
if (std.mem.eql(u8, bc.name, "@intCast")) {
if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8, bc1.name, "@as") and bc1.params.len == 2 and isAnyIntType(sem.canonType(trimSrc(&tree, bc1.params[0])))) {
const p2=unwrapGrouped(&tree,bc1.params[1]);if (tree.fullIf(p2)) |fi| {if (fi.ast.else_expr.unwrap()) |en| {const b_th=try z4(a,&z273(&sem),fi.ast.then_expr,0);const b_el=try z4(a,&z273(&sem),en,0);
if (b_th != null and b_el != null and std.mem.eql(u8, b_th.?.expr_str, "true") and std.mem.eql(u8, b_el.?.expr_str, "false")) {
const sp=nodeSpan(&tree,node);
const repl = try std.fmt.allocPrint(a, "(if ({s}) 1 else 0)", .{trimSrc(&tree, fi.ast.cond_expr)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA5_bool_roundtrip_and_macro_peel});loc_wrap += 1;continue;}}}}}}}}}}}if (edits.items.len==0) return false;if (try renderAppliedSpanEdits(gpa,current.*,edits.items)) |cand_z| {const cand_audit=try audit.auditSource(gpa,cand_z);if ((!cur_audit.passesHardZeroGates() or cand_audit.passesHardZeroGates()) and cand_audit.paretoImproves(cur_audit.*,cand_z.len,current.*.len)) {gpa.free(current.*);current.*=cand_z;cur_audit.*=cand_audit;rstats.sites_applied[@intFromEnum(RuleId.FA5_bool_roundtrip_and_macro_peel)] += loc_eq_ne + loc_wrap;rstats.fa5_eq_ne_zero_bool_sites += loc_eq_ne;rstats.fa5_int_bool_wrapper_sites += loc_wrap;return true;}gpa.free(cand_z);}return false;}inline fn z273(s:*const SemanticIndex) SemanticIndex {return s.*;}fn applyExactSameTypeAsPass(gpa:Allocator,current:*[:0]u8,cur_audit:*audit.AuditSummary,mask:RuleMask,rstats:*RuleStats,) !bool {if (!mask.has(.FA1_exact_same_type_as_peel)) return false;var arena=std.heap.ArenaAllocator.init(gpa);defer arena.deinit();const a=arena.allocator();var tree=try Ast.parse(a,current.*,.{ .mode=.zig});if (tree.errors.len!=0) return false;
const sem=try buildSemanticIndex(a,&tree);var edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var local_fa1:std.ArrayListUnmanaged(Fa1SiteEntry)=.empty;var n_ident:usize=0;var n_expr:usize=0;var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(&tree,&bbuf,node) orelse continue;
if (!std.mem.eql(u8, bc.name, "@as") or bc.params.len != 2) continue;
const inner_u=unwrapGrouped(&tree,bc.params[1]);var ibuf:[2]Ast.Node.Index=undefined;if (z283(&tree,&ibuf,inner_u)) |ibc| {
if (std.mem.eql(u8, ibc.name, "@as")) continue; }
const outer_as_fa1=z247(&tree,sem.parents,ni);const p_fa1=sem.parents[outer_as_fa1];if (p_fa1!=0) {const ptag=tree.nodeTag(@enumFromInt(p_fa1));if (ptag==.address_of or ptag==.field_access or ptag==.slice or ptag==.slice_open or ptag==.slice_sentinel) continue;}const as_ty_raw=trimSrc(&tree,bc.params[0]);
if (std.mem.indexOf(u8, as_ty_raw, "@TypeOf") != null or std.mem.indexOf(u8, as_ty_raw, "anytype") != null) continue;
const as_ty=sem.canonType(as_ty_raw);
if (!(isAnyIntType(as_ty) or isFloatType(as_ty) or std.mem.eql(u8, as_ty, "bool"))) continue;
if (exactStaticType(&sem,inner_u,0)) |expr_ty| {if (std.mem.eql(u8,expr_ty,as_ty)) {const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,inner_u);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA1_exact_same_type_as_peel});if (g_site_ledger) |led| {
const tclass: []const u8 = if (isAnyIntType(as_ty)) "int" else if (isFloatType(as_ty)) "float" else "bool";
const ptag_str: []const u8 = if (p_fa1 != 0) @tagName(tree.nodeTag(@enumFromInt(p_fa1))) else "root";
const optag_str:[]const u8=@tagName(tree.nodeTag(inner_u));try local_fa1.append(a,.{.doc_idx=led.cur_doc_idx,.file=led.cur_file,.as_type=try led.alloc.dupe(u8,as_ty),.type_class=tclass,.parent_tag=try led.alloc.dupe(u8,ptag_str),.operand_tag=try led.alloc.dupe(u8,optag_str),});}if (tree.nodeTag(inner_u)==.identifier) n_ident += 1 else n_expr += 1;}}}if (edits.items.len==0) return false;if (try renderAppliedSpanEdits(gpa,current.*,edits.items)) |cand_z| {const cand_audit=try audit.auditSource(gpa,cand_z);if ((!cur_audit.passesHardZeroGates() or cand_audit.passesHardZeroGates()) and cand_audit.paretoImproves(cur_audit.*,cand_z.len,current.*.len)) {gpa.free(current.*);current.*=cand_z;cur_audit.*=cand_audit;rstats.sites_applied[@intFromEnum(RuleId.FA1_exact_same_type_as_peel)] += n_ident + n_expr;rstats.fa1_ident_sites += n_ident;rstats.fa1_expr_sites += n_expr;if (g_site_ledger) |led| {try led.fa1_sites.appendSlice(led.alloc,local_fa1.items);}return true;}gpa.free(cand_z);}return false;}fn applyNestedDupAsPass(gpa:Allocator,current:*[:0]u8,cur_audit:*audit.AuditSummary,mask:RuleMask,rstats:*RuleStats,) !bool {if (!mask.has(.FA2_nested_dup_and_lit_wrapper_peel)) return false;
var arena=std.heap.ArenaAllocator.init(gpa);defer arena.deinit();const a=arena.allocator();var tree=try Ast.parse(a,current.*,.{ .mode=.zig});if (tree.errors.len!=0) return false;const sem=try buildSemanticIndex(a,&tree);var edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var count:usize=0;var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(&tree,&bbuf,node) orelse continue;
if (!std.mem.eql(u8, bc.name, "@as") or bc.params.len != 2) continue;
const out_ty_raw=trimSrc(&tree,bc.params[0]);const out_ty=sem.canonType(out_ty_raw);const p1=unwrapGrouped(&tree,bc.params[1]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8, bc1.name, "@as") and bc1.params.len == 2) {
const in_ty=sem.canonType(trimSrc(&tree,bc1.params[0]));if (std.mem.eql(u8,out_ty,in_ty)) {const sp=nodeSpan(&tree,node);
const repl = try std.fmt.allocPrint(a, "@as({s}, {s})", .{ out_ty_raw, trimSrc(&tree, bc1.params[1]) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA2_nested_dup_and_lit_wrapper_peel});count += 1;continue;}const p2=unwrapGrouped(&tree,bc1.params[1]);if (isNonNegLitNode(&tree,p2) and isStrictValueSubtype(in_ty,out_ty)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,p2))) |lv| {if (maxValueOfNarrowInt(in_ty)) |mv| {if (lv<=mv) {const sp=nodeSpan(&tree,node);
const repl = try std.fmt.allocPrint(a, "@as({s}, {s})", .{ out_ty_raw, trimSrc(&tree, p2) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA2_nested_dup_and_lit_wrapper_peel});count += 1;continue;}}}}if (!isDestInferredCastBuiltin(&tree,p2) and isStrictValueSubtype(in_ty,out_ty)) {if (exactStaticType(&sem,p2,0)) |src_ty| {if ((std.mem.eql(u8,src_ty,in_ty) or isStrictValueSubtype(src_ty,in_ty)) and isStrictValueSubtype(src_ty,out_ty)) {const sp=nodeSpan(&tree,node);
const repl = try std.fmt.allocPrint(a, "@as({s}, {s})", .{ out_ty_raw, trimSrc(&tree, p2) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA2_nested_dup_and_lit_wrapper_peel});count += 1;continue;}}}}
if (isFloatType(out_ty) and std.mem.eql(u8, bc1.name, "@floatFromInt") and bc1.params.len == 1) {
var p2=unwrapGrouped(&tree,bc1.params[0]);var is_neg_ffi=false;if (tree.nodeTag(p2)==.negation) {is_neg_ffi=true;p2=unwrapGrouped(&tree,tree.nodeData(p2).node);}var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {const int_ty=sem.canonType(trimSrc(&tree,bc2.params[0]));
if (std.mem.eql(u8, bc2.name, "@as") and bc2.params.len == 2 and isAnyIntType(int_ty) and (!is_neg_ffi or int_ty[0] == 'i')) {
const lit_n=unwrapGrouped(&tree,bc2.params[1]);if (tree.nodeTag(lit_n)==.number_literal) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_n))) |lv| {
if (lv <= (1 << 24) and !(is_neg_ffi and lv == 1 and hasEnclosingReturn(&tree, sem.parents, ni))) { // Exact in f32 and f64!
const sp=nodeSpan(&tree,node);
const sign_s: []const u8 = if (is_neg_ffi) "-" else "";
const repl = try std.fmt.allocPrint(a, "@as({s}, {s}{s})", .{ out_ty_raw, sign_s, trimSrc(&tree, lit_n) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA2_nested_dup_and_lit_wrapper_peel});count += 1;continue;}}}}}}
if (isFloatType(out_ty) and std.mem.eql(u8, bc1.name, "@floatCast") and bc1.params.len == 1) {
var p2=unwrapGrouped(&tree,bc1.params[0]);var is_neg_fc=false;if (tree.nodeTag(p2)==.negation) {is_neg_fc=true;p2=unwrapGrouped(&tree,tree.nodeData(p2).node);}var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {const src_fty=sem.canonType(trimSrc(&tree,bc2.params[0]));
if (std.mem.eql(u8, bc2.name, "@as") and bc2.params.len == 2 and isFloatType(src_fty)) {
const lit_n=unwrapGrouped(&tree,bc2.params[1]);const lit_s=trimSrc(&tree,lit_n);
const exact_ok = isExactPowerOfTwoFloatLit(lit_s) or (std.mem.eql(u8, out_ty, "f32") and std.mem.eql(u8, src_fty, "f64") and isBitExactF64ToF32Literal(lit_s));
if (tree.nodeTag(lit_n)==.number_literal and exact_ok) {const sp=nodeSpan(&tree,node);
const sign_s: []const u8 = if (is_neg_fc) "-" else "";
const repl = try std.fmt.allocPrint(a, "@as({s}, {s}{s})", .{ out_ty_raw, sign_s, lit_s });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA2_nested_dup_and_lit_wrapper_peel});count += 1;continue;}}}}} {var sbuf:[2]Ast.Node.Index=undefined;if (tree.fullStructInit(&sbuf,p1)) |fsi| {if (fsi.ast.type_expr.unwrap()) |te| {const te_raw=trimSrc(&tree,te);const te_canon=sem.canonType(te_raw);if (std.mem.eql(u8,te_raw,out_ty_raw) and std.mem.eql(u8,te_canon,out_ty)) {const outer_as=z247(&tree,sem.parents,ni);const p_as=sem.parents[outer_as];const ptag:Ast.Node.Tag=if (p_as!=0) tree.nodeTag(@enumFromInt(p_as)) else .root;const bad_parent=(ptag==.address_of or ptag==.slice or ptag==.slice_open or ptag==.slice_sentinel);var alias_hazard=false;if (ptag==.assign) {const alhs,_=tree.nodeData(@enumFromInt(p_as)).node_and_node;const alhs_u=unwrapGrouped(&tree,alhs);if (tree.nodeTag(alhs_u)==.identifier) {if (hasAnyIdentRefInTokenRange(&tree,tree.firstToken(p1),tree.lastToken(p1),tree.getNodeSource(alhs_u))) {alias_hazard=true;}} else {alias_hazard=true;}}if (!bad_parent and !alias_hazard) {const sp=nodeSpan(&tree,node);
const repl = try std.fmt.allocPrint(a, "({s})", .{trimSrc(&tree, p1)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA2_nested_dup_and_lit_wrapper_peel});count += 1;continue;}}}}}
if (out_ty.len >= 2 and out_ty[0] == 'i' and tree.nodeTag(p1) == .negation) {
const neg_sub=unwrapGrouped(&tree,tree.nodeData(p1).node);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,neg_sub)) |bc2| {const in_ty=sem.canonType(trimSrc(&tree,bc2.params[0]));const same_or_signed_widen=std.mem.eql(u8,in_ty,out_ty) or
(in_ty.len >= 2 and in_ty[0] == 'i' and isStrictValueSubtype(in_ty, out_ty));
if (std.mem.eql(u8, bc2.name, "@as") and bc2.params.len == 2 and same_or_signed_widen) {
const lit_n=unwrapGrouped(&tree,bc2.params[1]);if (tree.nodeTag(lit_n)==.number_literal) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_n))) |lv| {const outer_as=z247(&tree,sem.parents,ni);const p_as=sem.parents[outer_as];
const in_ret = (p_as != 0 and tree.nodeTag(@enumFromInt(p_as)) == .@"return");
if (!(in_ret and lv==1)) {if (maxValueOfNarrowInt(in_ty)) |mv| {if (lv<=mv) {const sp=nodeSpan(&tree,node);
const repl = try std.fmt.allocPrint(a, "@as({s}, -{s})", .{ out_ty_raw, trimSrc(&tree, lit_n) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA2_nested_dup_and_lit_wrapper_peel});count += 1;continue;}}}}}}}}}if (edits.items.len==0) return false;if (try renderAppliedSpanEdits(gpa,current.*,edits.items)) |cand_z| {const cand_audit=try audit.auditSource(gpa,cand_z);if ((!cur_audit.passesHardZeroGates() or cand_audit.passesHardZeroGates()) and cand_audit.paretoImproves(cur_audit.*,cand_z.len,current.*.len)) {gpa.free(current.*);current.*=cand_z;cur_audit.*=cand_audit;rstats.sites_applied[@intFromEnum(RuleId.FA2_nested_dup_and_lit_wrapper_peel)] += count;return true;}gpa.free(cand_z);}return false;}fn isDestInferredCastBuiltin(tree:*const Ast,node:Ast.Node.Index) bool {const u=unwrapGrouped(tree,node);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return false;
return std.mem.eql(u8, bc.name, "@intCast") or
std.mem.eql(u8, bc.name, "@truncate") or
std.mem.eql(u8, bc.name, "@bitCast") or
std.mem.eql(u8, bc.name, "@floatCast") or
std.mem.eql(u8, bc.name, "@floatFromInt") or
std.mem.eql(u8, bc.name, "@intFromFloat") or
std.mem.eql(u8, bc.name, "@ptrCast") or
std.mem.eql(u8, bc.name, "@alignCast") or
std.mem.eql(u8, bc.name, "@constCast") or
std.mem.eql(u8, bc.name, "@ptrFromInt"); }
fn applyVarDeclPromoteAndTypedSinkPass(gpa:Allocator,current:*[:0]u8,cur_audit:*audit.AuditSummary,mask:RuleMask,rstats:*RuleStats,) !bool {if (!mask.has(.FA3_vardecl_promote_and_exact_sink_peel)) return false;var arena=std.heap.ArenaAllocator.init(gpa);defer arena.deinit();const a=arena.allocator();var tree=try Ast.parse(a,current.*,.{ .mode=.zig});if (tree.errors.len!=0) return false;const sem=try buildSemanticIndex(a,&tree);var edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var local_fa3b:std.ArrayListUnmanaged(Fa3bSiteEntry)=.empty;var n_prom:usize=0;var n_sink:usize=0;var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);if (tree.fullVarDecl(node)) |vd| {if (vd.ast.type_node==.none and vd.ast.align_node==.none and vd.ast.addrspace_node==.none and vd.ast.section_node==.none) {if (vd.ast.init_node.unwrap()) |in_n| {var bbuf:[2]Ast.Node.Index=undefined;if (z283(&tree,&bbuf,in_n)) |bc| {
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
const name_tok=vd.ast.mut_token + 1;if (tree.tokenTag(name_tok)==.identifier) {const name_sp=z272(&tree,name_tok);const init_sp=nodeSpan(&tree,in_n);if (init_sp.start > name_sp.end) {const ty_src=trimSrc(&tree,bc.params[0]);const val_src=trimSrc(&tree,bc.params[1]);
const repl = try std.fmt.allocPrint(a, ": {s} = {s}", .{ ty_src, val_src });
try edits.append(a,.{ .start=name_sp.end,.end=init_sp.end,.replacement=repl,.rule_id=.FA3_vardecl_promote_and_exact_sink_peel});n_prom += 1;continue;}}}}}}}var bbuf:[2]Ast.Node.Index=undefined;if (z283(&tree,&bbuf,node)) |bc| {
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
const as_ty=sem.canonType(trimSrc(&tree,bc.params[0]));const inner=unwrapGrouped(&tree,bc.params[1]);
if (isDestInferredCastBuiltin(&tree, inner)) continue; // Handled in FA4!
var sink_opt=z60(&sem,ni);if (sink_opt==null and tree.nodeTag(inner)==.number_literal) {const outer_as=z247(&tree,sem.parents,ni);const p_as=sem.parents[outer_as];if (p_as!=0 and tree.nodeTag(@enumFromInt(p_as))==.negation) {if (z60(&sem,p_as)) |nsink| {
if (isFloatType(nsink.ty) or (nsink.ty.len > 0 and nsink.ty[0] == 'i')) {
sink_opt=nsink;}}}}if (sink_opt) |sink| {const wider_lit_sink_ok=(sink.kind!=.outer_as_branch and isAnyIntType(as_ty) and isAnyIntType(sink.ty) and isStrictValueSubtype(as_ty,sink.ty) and isNonNegLitNode(&tree,inner) and fitsNonNegComptimeIntInType(&tree,inner,as_ty));if (std.mem.eql(u8,sink.ty,as_ty) or wider_lit_sink_ok) {
if (sink.kind == .assign_lhs_typed and !(isAnyIntType(as_ty) or isFloatType(as_ty) or std.mem.eql(u8, as_ty, "bool"))) continue;
const inner_s=trimSrc(&tree,inner);const outer_as_n09=z247(&tree,sem.parents,ni);const p_as_n09=sem.parents[outer_as_n09];const is_neg_in_if_branch=if (p_as_n09!=0 and tree.nodeTag(@enumFromInt(p_as_n09))==.negation) blk_if:{const outer_neg=z247(&tree,sem.parents,p_as_n09);const gp_neg=sem.parents[outer_neg];
break :blk_if (gp_neg != 0 and (tree.nodeTag(@enumFromInt(gp_neg)) == .@"if" or tree.nodeTag(@enumFromInt(gp_neg)) == .if_simple));
} else false;
if ((sink.kind == .fn_return_exact or sink.kind == .fn_return_errunion) and !is_neg_in_if_branch and (std.mem.indexOf(u8, inner_s, "-1") != null or std.mem.eql(u8, inner_s, "1")) and !isExactTypedIfExprMatchingReturnV35(&sem, inner, as_ty)) {
continue;}
if (sink.kind == .outer_as_branch and std.mem.eql(u8, inner_s, "null")) continue;
const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,inner);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA3_vardecl_promote_and_exact_sink_peel});if (g_site_ledger) |led| {const outer_as_chk=z247(&tree,sem.parents,ni);const p_as_chk=sem.parents[outer_as_chk];const is_neg=(p_as_chk!=0 and tree.nodeTag(@enumFromInt(p_as_chk))==.negation);try local_fa3b.append(a,.{.doc_idx=led.cur_doc_idx,.file=led.cur_file,.as_type=try led.alloc.dupe(u8,as_ty),.sink_type=try led.alloc.dupe(u8,sink.ty),.sink_kind=@tagName(sink.kind),.is_negated_literal=is_neg,.inner_tag=@tagName(tree.nodeTag(inner)),});}n_sink += 1;}}}}}if (edits.items.len==0) return false;if (try renderAppliedSpanEdits(gpa,current.*,edits.items)) |cand_z| {const cand_audit=try audit.auditSource(gpa,cand_z);if ((!cur_audit.passesHardZeroGates() or cand_audit.passesHardZeroGates()) and cand_audit.paretoImproves(cur_audit.*,cand_z.len,current.*.len)) {gpa.free(current.*);current.*=cand_z;cur_audit.*=cand_audit;rstats.sites_applied[@intFromEnum(RuleId.FA3_vardecl_promote_and_exact_sink_peel)] += n_prom + n_sink;rstats.fa3_vardecl_promote_sites += n_prom;rstats.fa3_typed_sink_sites += n_sink;
if (g_site_ledger) |led| {try led.fa3b_sink_sites.appendSlice(led.alloc,local_fa3b.items);}return true;}gpa.free(cand_z);}return false;}const NarrowLowered=struct {code:[]const u8,casts_saved:usize,has_runtime_type:bool,may_have_high_bits_in_wide:bool,had_wide_overflow:bool=false,upper_bound:u128,};fn tryLowerExprToNarrowUnsigned(alloc:Allocator,sem:*const SemanticIndex,raw_node:Ast.Node.Index,target_u:[]const u8,depth:usize,) !?NarrowLowered {if (depth > 32) return null;const tree=sem.tree;const W=z242(target_u) orelse return null;if (!(W==8 or W==16 or W==32)) return null;const max_v=maxValueOfNarrowInt(target_u) orelse return null;const node=unwrapGrouped(tree,raw_node);const tag=tree.nodeTag(node);if (isNonNegLitNode(tree,node)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,node)) orelse return null;if (lv > max_v) return null;return .{.code=trimSrc(tree,node),.casts_saved=0,.has_runtime_type=false,.may_have_high_bits_in_wide=false,.upper_bound=lv,};}var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,node)) |bc| {
if (std.mem.eql(u8, bc.name, "@as") and bc.params.len == 2) {
const t_as=sem.canonType(trimSrc(tree,bc.params[0]));const w_as=z242(t_as) orelse return null;if (w_as < W) return null;const sub=unwrapGrouped(tree,bc.params[1]);if (try tryLowerExprToNarrowUnsigned(alloc,sem,sub,target_u,depth + 1)) |sub_l| {
if (t_as[0] == 'i' and w_as == W and sub_l.upper_bound > (max_v >> 1)) return null;
return .{.code=sub_l.code,.casts_saved=sub_l.casts_saved + 1,.has_runtime_type=sub_l.has_runtime_type,.may_have_high_bits_in_wide=sub_l.may_have_high_bits_in_wide,.had_wide_overflow=sub_l.had_wide_overflow,.upper_bound=sub_l.upper_bound,};}if (exactStaticType(sem,sub,0)) |sty| {if (isUnsignedIntAtLeast2(sty) and isStrictValueSubtype(sty,target_u)) {const ub=maxValueOfNarrowInt(sty) orelse return null;return .{
.code = try std.fmt.allocPrint(alloc, "@as({s}, {s})", .{ target_u, trimSrc(tree, sub) }), .casts_saved = 0, .has_runtime_type = true, .may_have_high_bits_in_wide = false, .upper_bound = ub, }; } }
if (std.mem.eql(u8,t_as,target_u)) {return .{.code=try safeExprStr(alloc,tree,node),.casts_saved=0,.has_runtime_type=true,.may_have_high_bits_in_wide=false,.upper_bound=max_v,};}return null;}
if ((std.mem.eql(u8, bc.name, "@bitCast") or std.mem.eql(u8, bc.name, "@truncate")) and bc.params.len == 1) {
const sub=unwrapGrouped(tree,bc.params[0]);if (try tryLowerExprToNarrowUnsigned(alloc,sem,sub,target_u,depth + 1)) |sub_l| {
const is_tr = std.mem.eql(u8, bc.name, "@truncate");
return .{.code=sub_l.code,.casts_saved=sub_l.casts_saved + 1,.has_runtime_type=sub_l.has_runtime_type,.may_have_high_bits_in_wide=if (is_tr) false else sub_l.may_have_high_bits_in_wide,.had_wide_overflow=if (is_tr) false else sub_l.had_wide_overflow,.upper_bound=sub_l.upper_bound,};}return null;}return null;}switch (tag) {.bit_and,.bit_or,.bit_xor=>{const lhs,const rhs=tree.nodeData(node).node_and_node;if (tag==.bit_and) {const ru_m=unwrapGrouped(tree,rhs);if (isNonNegLitNode(tree,ru_m)) {if (parseNonNegIntOrCharLit(trimSrc(tree,ru_m))) |mask_v| {if (mask_v<=max_v) {const lu_m=unwrapGrouped(tree,lhs);if (isAsNonNegLit(sem,lu_m)) |al_m| {if (isUnsignedIntAtLeast2(al_m.ty)) {if (parseNonNegIntOrCharLit(trimSrc(tree,al_m.lit_node))) |lit_v| {if (z233(al_m.ty)) |amv| {if (lit_v<=amv) {return .{
.code = try std.fmt.allocPrint(alloc, "({s} & {s})", .{ trimSrc(tree, al_m.lit_node), trimSrc(tree, ru_m) }), .casts_saved = 1, .has_runtime_type = false, .may_have_high_bits_in_wide = false, .upper_bound = lit_v & mask_v, }; } } } }
} else if (tree.nodeTag(lu_m)==.shr) {const sh_l,const sh_r=tree.nodeData(lu_m).node_and_node;const sh_ru=unwrapGrouped(tree,sh_r);if (isAsNonNegLit(sem,sh_l)) |al_s| {if (isUnsignedIntAtLeast2(al_s.ty) and isNonNegLitNode(tree,sh_ru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,al_s.lit_node))) |lit_v| {if (parseNonNegIntOrCharLit(trimSrc(tree,sh_ru))) |k_v| {if (z242(al_s.ty)) |aw| {if (z233(al_s.ty)) |amv| {if (lit_v<=amv and k_v < aw) {const sh_amt:u7=@intCast(k_v);return .{
.code = try std.fmt.allocPrint(alloc, "(({s} >> {s}) & {s})", .{ trimSrc(tree, al_s.lit_node), trimSrc(tree, sh_ru), trimSrc(tree, ru_m) }), .casts_saved = 1, .has_runtime_type = false, .may_have_high_bits_in_wide = false, .upper_bound = (lit_v >> sh_amt) & mask_v, }; } } } } } } } } } }
} else if (tree.nodeTag(ru_m)==.bit_not) {const not_sub=unwrapGrouped(tree,tree.nodeData(ru_m).node);if (tree.nodeTag(not_sub)==.shl) {const sh_l,const sh_r=tree.nodeData(not_sub).node_and_node;const sh_ru=unwrapGrouped(tree,sh_r);if (isAsNonNegLit(sem,sh_l)) |al_s| {if (isAnyIntType(al_s.ty) and isNonNegLitNode(tree,sh_ru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,al_s.lit_node))) |lit_v| {if (parseNonNegIntOrCharLit(trimSrc(tree,sh_ru))) |k_v| {if (k_v < W and (lit_v << @intCast(k_v))<=max_v) {if (try tryLowerExprToNarrowUnsigned(alloc,sem,lhs,target_u,depth + 1)) |l_sub| {return .{
.code = try std.fmt.allocPrint(alloc, "({s} & ~(@as({s}, {s}) << {s}))", .{ l_sub.code, target_u, trimSrc(tree, al_s.lit_node), trimSrc(tree, sh_ru) }), .casts_saved = l_sub.casts_saved, .has_runtime_type = true, .may_have_high_bits_in_wide = false, .upper_bound = max_v, }; } } } } } } } } }
const l_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,lhs,target_u,depth + 1)) orelse return null;const r_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,rhs,target_u,depth + 1)) orelse return null;const op_s:[]const u8=switch (tag) {
.bit_and => "&", .bit_or => "|", .bit_xor => "^", else => unreachable, };
const ub:u128=if (tag==.bit_and) @min(l_res.upper_bound,r_res.upper_bound) else max_v;const hi_bits:bool=if (tag==.bit_and)
(l_res.may_have_high_bits_in_wide and r_res.may_have_high_bits_in_wide)
else
(l_res.may_have_high_bits_in_wide or r_res.may_have_high_bits_in_wide);return .{
.code = try std.fmt.allocPrint(alloc, "({s} {s} {s})", .{ l_res.code, op_s, r_res.code }), .casts_saved = l_res.casts_saved + r_res.casts_saved, .has_runtime_type = l_res.has_runtime_type or r_res.has_runtime_type, .may_have_high_bits_in_wide = hi_bits, .had_wide_overflow = l_res.had_wide_overflow or r_res.had_wide_overflow, .upper_bound = ub, };
},.shl,.shr=>{const lhs,const rhs=tree.nodeData(node).node_and_node;const ru=unwrapGrouped(tree,rhs);if (!isNonNegLitNode(tree,ru)) return null;const k_val=parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse return null;if (k_val>=W) return null;const k_shift:u7=@intCast(k_val);const l_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,lhs,target_u,depth + 1)) orelse return null;if (tag==.shr) {if (l_res.may_have_high_bits_in_wide) return null;return .{
.code = try std.fmt.allocPrint(alloc, "({s} >> {s})", .{ l_res.code, trimSrc(tree, ru) }), .casts_saved = l_res.casts_saved, .has_runtime_type = l_res.has_runtime_type, .may_have_high_bits_in_wide = false, .had_wide_overflow = l_res.had_wide_overflow, .upper_bound = l_res.upper_bound >> k_shift, };
} else {const shifted_ub=l_res.upper_bound << k_shift;if (shifted_ub > max_v and !l_res.has_runtime_type) return null;return .{
.code = try std.fmt.allocPrint(alloc, "({s} << {s})", .{ l_res.code, trimSrc(tree, ru) }), .casts_saved = l_res.casts_saved, .has_runtime_type = l_res.has_runtime_type, .may_have_high_bits_in_wide = l_res.may_have_high_bits_in_wide or (shifted_ub > max_v), .had_wide_overflow = l_res.had_wide_overflow or (shifted_ub > max_v), .upper_bound = if (shifted_ub > max_v) max_v else shifted_ub, }; }
},.mul,.add=>{const lhs,const rhs=tree.nodeData(node).node_and_node;const l_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,lhs,target_u,depth + 1)) orelse return null;const r_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,rhs,target_u,depth + 1)) orelse return null;if (l_res.may_have_high_bits_in_wide or r_res.may_have_high_bits_in_wide) return null;const comb_ub:u128=if (tag==.mul) l_res.upper_bound * r_res.upper_bound else l_res.upper_bound + r_res.upper_bound;if (comb_ub > max_v) return null;
const op_s: []const u8 = if (tag == .mul) "*" else "+";
return .{
.code = try std.fmt.allocPrint(alloc, "({s} {s} {s})", .{ l_res.code, op_s, r_res.code }), .casts_saved = l_res.casts_saved + r_res.casts_saved, .has_runtime_type = l_res.has_runtime_type or r_res.has_runtime_type, .may_have_high_bits_in_wide = false, .upper_bound = comb_ub, };
},.add_wrap,.sub_wrap,.mul_wrap=>{const lhs,const rhs=tree.nodeData(node).node_and_node;const l_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,lhs,target_u,depth + 1)) orelse return null;const r_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,rhs,target_u,depth + 1)) orelse return null;if (!l_res.has_runtime_type and !r_res.has_runtime_type) return null;const comb_ub:u128=switch (tag) {.add_wrap=>l_res.upper_bound + r_res.upper_bound,.mul_wrap=>l_res.upper_bound * r_res.upper_bound,.sub_wrap=>max_v + 1,else=>unreachable,};const hi_bits=l_res.may_have_high_bits_in_wide or r_res.may_have_high_bits_in_wide or (comb_ub > max_v);const op_s:[]const u8=switch (tag) {
.add_wrap => "+%", .sub_wrap => "-%", .mul_wrap => "*%", else => unreachable, };
return .{
.code = try std.fmt.allocPrint(alloc, "({s} {s} {s})", .{ l_res.code, op_s, r_res.code }), .casts_saved = l_res.casts_saved + r_res.casts_saved, .has_runtime_type = true, .may_have_high_bits_in_wide = hi_bits, .had_wide_overflow = l_res.had_wide_overflow or r_res.had_wide_overflow or (comb_ub > max_v), .upper_bound = if (comb_ub > max_v) max_v else comb_ub, };
}, .@"if", .if_simple => {
const fi=tree.fullIf(node) orelse return null;const else_n=fi.ast.else_expr.unwrap() orelse return null;const t_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,fi.ast.then_expr,target_u,depth + 1)) orelse return null;const e_res=(try tryLowerExprToNarrowUnsigned(alloc,sem,else_n,target_u,depth + 1)) orelse return null;if (t_res.has_runtime_type or e_res.has_runtime_type) {return .{
.code = try std.fmt.allocPrint(alloc, "(if ({s}) {s} else {s})", .{ trimSrc(tree, fi.ast.cond_expr), t_res.code, e_res.code }), .casts_saved = t_res.casts_saved + e_res.casts_saved, .has_runtime_type = true, .may_have_high_bits_in_wide = t_res.may_have_high_bits_in_wide or e_res.may_have_high_bits_in_wide, .upper_bound = @max(t_res.upper_bound, e_res.upper_bound), };
} else if (t_res.casts_saved + e_res.casts_saved>=1) {return .{
.code = try std.fmt.allocPrint(alloc, "(if ({s}) @as({s}, {s}) else {s})", .{ trimSrc(tree, fi.ast.cond_expr), target_u, t_res.code, e_res.code }), .casts_saved = (t_res.casts_saved + e_res.casts_saved) - 1, .has_runtime_type = true, .may_have_high_bits_in_wide = t_res.may_have_high_bits_in_wide or e_res.may_have_high_bits_in_wide, .upper_bound = @max(t_res.upper_bound, e_res.upper_bound), }; }
return null;},else=>{},}if (exactStaticType(sem,node,0)) |ety| {if (std.mem.eql(u8,ety,target_u)) {return .{.code=try safeExprStr(alloc,tree,node),.casts_saved=0,.has_runtime_type=true,.may_have_high_bits_in_wide=false,.upper_bound=max_v,};}}return null;}fn stripOuterParensIfClean(s:[]const u8) []const u8 {
if (s.len >= 2 and s[0] == '(' and s[s.len - 1] == ')') {
var depth:usize=0;for (s[0 .. s.len - 1]) |c| {
if (c == '(') depth += 1 else if (c == ')') {
if (depth==0) return s;depth -= 1;}}if (depth==1) return s[1 .. s.len - 1];}return s;}fn z98(tree:*const Ast,root_n:Ast.Node.Index) bool {const ftok=tree.firstToken(root_n);const ltok=tree.lastToken(root_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf>=ftok and kl<=ltok) {const ktag=tree.nodeTag(kn);if (ktag==.bit_and or ktag==.shr) return true;}}return false;}fn isDirectAsTruncateToType(sem:*const SemanticIndex,raw_n:Ast.Node.Index,target_u:[]const u8) ?struct {as_node:Ast.Node.Index,x_inner:Ast.Node.Index,wide_ty:[]const u8,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);var b1:[2]Ast.Node.Index=undefined;const bc1=z283(tree,&b1,u) orelse return null;
if (!std.mem.eql(u8, bc1.name, "@as") or bc1.params.len != 2) return null;
const as_ty=sem.canonType(trimSrc(tree,bc1.params[0]));if (!std.mem.eql(u8,as_ty,target_u)) return null;const tr_n=unwrapGrouped(tree,bc1.params[1]);var b2:[2]Ast.Node.Index=undefined;const bc2=z283(tree,&b2,tr_n) orelse return null;
if (!std.mem.eql(u8, bc2.name, "@truncate") or bc2.params.len != 1) return null;
const x_in=unwrapGrouped(tree,bc2.params[0]);if (isDestInferredCastBuiltin(tree,x_in)) return null;const xty=exactStaticType(sem,x_in,0) orelse return null;if (!isUnsignedIntAtLeast2(xty) or std.mem.eql(u8,xty,target_u)) return null;const w_x=z242(xty) orelse return null;const w_t=z242(target_u) orelse return null;if (w_x < w_t) return null;return .{ .as_node=u,.x_inner=x_in,.wide_ty=xty};}fn z40(sem:*const SemanticIndex,root_n:Ast.Node.Index,target_u:[]const u8) bool {const tree=sem.tree;const ftok=tree.firstToken(root_n);const ltok=tree.lastToken(root_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);if (tree.firstToken(kn)>=ftok and tree.lastToken(kn)<=ltok) {if (isDirectAsTruncateToType(sem,kn,target_u)!=null) return true;}}return false;}fn z41(tree:*const Ast,root_n:Ast.Node.Index) bool {const ftok=tree.firstToken(root_n);const ltok=tree.lastToken(root_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);if (tree.firstToken(kn)>=ftok and tree.lastToken(kn)<=ltok) {if (isDestInferredCastBuiltin(tree,kn)) return true;}}return false;}const RingTruncateLift=struct {code:[]const u8,wide_ty:?[]const u8,as_saved:usize,tr_saved:usize,};
fn z275(alloc:Allocator,sem:*const SemanticIndex,raw_node:Ast.Node.Index,target_u:[]const u8,depth:usize,) !?RingTruncateLift {if (depth > 16) return null;const tree=sem.tree;const node=unwrapGrouped(tree,raw_node);if (isDirectAsTruncateToType(sem,node,target_u)) |at| {if (z40(sem,at.x_inner,target_u)) return null;return .{.code=try safeExprStr(alloc,tree,at.x_inner),.wide_ty=at.wide_ty,.as_saved=1,.tr_saved=1,};}if (!z40(sem,node,target_u)) {if (isNonNegLitNode(tree,node) and fitsNonNegComptimeIntInType(tree,node,target_u)) {return .{.code=trimSrc(tree,node),.wide_ty=null,.as_saved=0,.tr_saved=0,};}if (!z41(tree,node) and !z42(tree,node) and !isAsBuiltinCallNode(tree,node)) {if (exactStaticType(sem,node,0)) |nty| {if (std.mem.eql(u8,nty,target_u) or (isUnsignedIntAtLeast2(nty) and isUnsignedIntAtLeast2(target_u) and isStrictValueSubtype(nty,target_u))) {return .{.code=try safeExprStr(alloc,tree,node),.wide_ty=null,.as_saved=0,.tr_saved=0,};}}}return null;}const tag=tree.nodeTag(node);switch (tag) {.bit_xor,.bit_or,.bit_and,.add_wrap,.sub_wrap,.mul_wrap=>{const lhs,const rhs=tree.nodeData(node).node_and_node;
const l_res=(try z275(alloc,sem,lhs,target_u,depth + 1)) orelse return null;const r_res=(try z275(alloc,sem,rhs,target_u,depth + 1)) orelse return null;if (l_res.wide_ty!=null and r_res.wide_ty!=null and !std.mem.eql(u8,l_res.wide_ty.?,r_res.wide_ty.?)) {return null;}const comb_wty=l_res.wide_ty orelse r_res.wide_ty;if (comb_wty==null) return null;const op_s:[]const u8=switch (tag) {
.bit_xor => "^", .bit_or => "|", .bit_and => "&", .add_wrap => "+%", .sub_wrap => "-%", .mul_wrap => "*%", else => unreachable, };
return .{
.code = try std.fmt.allocPrint(alloc, "({s} {s} {s})", .{ l_res.code, op_s, r_res.code }), .wide_ty = comb_wty, .as_saved = l_res.as_saved + r_res.as_saved, .tr_saved = l_res.tr_saved + r_res.tr_saved, };
},.shl=>{const lhs,const rhs=tree.nodeData(node).node_and_node;const ru=unwrapGrouped(tree,rhs);if (!isNonNegLitNode(tree,ru)) return null;const k_sh=parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse return null;const w_t=z242(target_u) orelse return null;if (k_sh>=w_t) return null;const l_res=(try z275(alloc,sem,lhs,target_u,depth + 1)) orelse return null;if (l_res.wide_ty==null) return null;return .{
.code = try std.fmt.allocPrint(alloc, "({s} << {s})", .{ l_res.code, trimSrc(tree, ru) }), .wide_ty = l_res.wide_ty, .as_saved = l_res.as_saved, .tr_saved = l_res.tr_saved, };
},.shr=>{const lhs,const rhs=tree.nodeData(node).node_and_node;const lu=unwrapGrouped(tree,lhs);const ru=unwrapGrouped(tree,rhs);if (!isNonNegLitNode(tree,ru)) return null;const k_sh=parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse return null;const w_t=z242(target_u) orelse return null;if (k_sh>=w_t) return null;const max_t=maxValueOfNarrowInt(target_u) orelse return null;if (isDirectAsTruncateToType(sem,lu,target_u)) |at_s| {if (!z40(sem,at_s.x_inner,target_u) and
(z124(sem,at_s.x_inner,target_u) or
z215(sem,at_s.x_inner,max_t))) {const x_s=try safeExprStr(alloc,tree,at_s.x_inner);return .{
.code = try std.fmt.allocPrint(alloc, "({s} >> {s})", .{ x_s, trimSrc(tree, ru) }), .wide_ty = at_s.wide_ty, .as_saved = 1, .tr_saved = 1, }; } }
return null;},else=>return null,}}fn z6(sem:*const SemanticIndex,raw_if_node:Ast.Node.Index,) ?struct{max_v:u128,var_name:[]const u8} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_if_node);var b_min:[2]Ast.Node.Index=undefined;if (z283(tree,&b_min,u)) |bc_m| {
if (std.mem.eql(u8, bc_m.name, "@min") and bc_m.params.len == 2) {
const p0=unwrapGrouped(tree,bc_m.params[0]);const p1=unwrapGrouped(tree,bc_m.params[1]);const var_n:?Ast.Node.Index=if (tree.nodeTag(p0)==.identifier and isNonNegLitNode(tree,p1))
p0
else if (tree.nodeTag(p1)==.identifier and isNonNegLitNode(tree,p0))
p1
else
null;const lit_n:Ast.Node.Index=if (var_n!=null and var_n.?==p0) p1 else p0;if (var_n) |vn| {const lv=parseNonNegIntOrCharLit(trimSrc(tree,lit_n)) orelse return null;const vty=exactStaticType(sem,vn,0) orelse return null;if (isUnsignedIntAtLeast2(vty)) {return .{ .max_v=lv,.var_name=tree.getNodeSource(vn)};}}}}const fi=tree.fullIf(u) orelse return null;const else_n=fi.ast.else_expr.unwrap() orelse return null;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);const then_u=unwrapGrouped(tree,fi.ast.then_expr);const else_u=unwrapGrouped(tree,else_n);const ctag=tree.nodeTag(cond_u);if (ctag==.greater_than or ctag==.greater_or_equal) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const clhs_u=unwrapGrouped(tree,clhs);const crhs_u=unwrapGrouped(tree,crhs);if (tree.nodeTag(clhs_u)!=.identifier or tree.nodeTag(else_u)!=.identifier) return null;const vname=tree.getNodeSource(clhs_u);if (!std.mem.eql(u8,vname,tree.getNodeSource(else_u))) return null;if (!isNonNegLitNode(tree,crhs_u) or !isNonNegLitNode(tree,then_u)) return null;const l_cond=parseNonNegIntOrCharLit(trimSrc(tree,crhs_u)) orelse return null;
const l_then=parseNonNegIntOrCharLit(trimSrc(tree,then_u)) orelse return null;if (l_cond!=l_then) return null;const vty=exactStaticType(sem,clhs_u,0) orelse return null;if (!isUnsignedIntAtLeast2(vty)) return null;return .{ .max_v=l_then,.var_name=vname};}return null;}fn z5(sem:*const SemanticIndex,raw_expr:Ast.Node.Index,depth:usize,) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_expr);if (z6(sem,u)) |dc| return dc.max_v;if (tree.fullIf(u)) |fi| {const else_n=fi.ast.else_expr.unwrap() orelse return null;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);const then_u=unwrapGrouped(tree,fi.ast.then_expr);const else_u=unwrapGrouped(tree,else_n);const ctag=tree.nodeTag(cond_u);if ((ctag==.less_than or ctag==.less_or_equal) and isNonNegLitNode(tree,then_u)) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const clhs_u=unwrapGrouped(tree,clhs);const crhs_u=unwrapGrouped(tree,crhs);if (tree.nodeTag(clhs_u)==.identifier and isNonNegLitNode(tree,crhs_u)) {const l_cond=parseNonNegIntOrCharLit(trimSrc(tree,crhs_u)) orelse return null;const l_then=parseNonNegIntOrCharLit(trimSrc(tree,then_u)) orelse return null;if (l_cond==l_then) {
if (z6(sem,else_u)) |dc_hi| {if (std.mem.eql(u8,tree.getNodeSource(clhs_u),dc_hi.var_name) and l_then<=dc_hi.max_v) {return dc_hi.max_v;}}}}}return null;}if (tree.nodeTag(u)==.identifier) {const ri=sem.resolveIdent(tree.firstToken(u),tree.getNodeSource(u)) orelse return null;if (ri.shadowed or ri.is_param or !ri.decl.is_const or ri.decl.init_node==0 or ri.decl.is_for_elem_capture) return null;return z5(sem,@enumFromInt(ri.decl.init_node),depth + 1);}if (tree.nodeTag(u)==.shl) {const sl,const sr=tree.nodeData(u).node_and_node;const slu=unwrapGrouped(tree,sl);var k_base:?u128=null;if (isNonNegLitNode(tree,slu)) {k_base=parseNonNegIntOrCharLit(trimSrc(tree,slu));} else if (isAsNonNegLit(sem,slu)) |al| {k_base=parseNonNegIntOrCharLit(trimSrc(tree,al.lit_node));}const kb=k_base orelse return null;var sr_in=unwrapGrouped(tree,sr);var b_ic:[2]Ast.Node.Index=undefined;if (z283(tree,&b_ic,sr_in)) |bc_ic| {
if (std.mem.eql(u8, bc_ic.name, "@intCast") and bc_ic.params.len == 1) {
sr_in=unwrapGrouped(tree,bc_ic.params[0]);}}const max_sh=z5(sem,sr_in,depth + 1) orelse return null;if (max_sh>=63) return null;return kb << @intCast(max_sh);}if (tree.nodeTag(u)==.shr) {const sl,const sr=tree.nodeData(u).node_and_node;const sru=unwrapGrouped(tree,sr);if (!isNonNegLitNode(tree,sru)) return null;const k_shr=parseNonNegIntOrCharLit(trimSrc(tree,sru)) orelse return null;if (k_shr>=64) return null;const lhs_max=z5(sem,sl,depth + 1) orelse return null;return lhs_max >> @intCast(k_shr);}return null;}fn z124(sem:*const SemanticIndex,raw_wide_expr:Ast.Node.Index,narrow_u:[]const u8) bool {const max_n=maxValueOfNarrowInt(narrow_u) orelse return false;const max_v=z5(sem,raw_wide_expr,0) orelse return false;return max_v<=max_n;}fn z7(sem:*const SemanticIndex,decl_node_idx:u32) ?u128 {const tree=sem.tree;if (decl_node_idx==0 or decl_node_idx>=tree.nodes.len) return null;const fnode:Ast.Node.Index=@enumFromInt(decl_node_idx);const ff=tree.fullFor(fnode) orelse return null;if (ff.ast.inputs.len!=1) return null;const inp=ff.ast.inputs[0];if (tree.nodeTag(inp)!=.for_range) return null;const r_lo,const r_hi_opt=tree.nodeData(inp).node_and_opt_node;
const r_hi=r_hi_opt.unwrap() orelse return null;const lo_u=unwrapGrouped(tree,r_lo);const hi_u=unwrapGrouped(tree,r_hi);if (!isNonNegLitNode(tree,lo_u)) return null;const lo_v=parseNonNegIntOrCharLit(trimSrc(tree,lo_u)) orelse return null;if (lo_v!=0) return null;if (isNonNegLitNode(tree,hi_u)) {return parseNonNegIntOrCharLit(trimSrc(tree,hi_u));}return z5(sem,hi_u,0);}fn z103(tree:*const Ast,var_name:[]const u8,start_tok:Ast.TokenIndex,end_tok:Ast.TokenIndex,check_writes:bool,check_addr:bool,) bool {for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < start_tok or kl > end_tok) continue;const ktag=tree.nodeTag(kn);if (check_addr and ktag==.address_of) {const sub=unwrapGrouped(tree,tree.nodeData(kn).node);if (tree.nodeTag(sub)==.identifier and std.mem.eql(u8,tree.getNodeSource(sub),var_name)) return true;}if (check_writes) {switch (ktag) {.assign,.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_shl,.assign_shl_sat,.assign_shr,.assign_bit_and,.assign_bit_or,.assign_bit_xor,=> {
const alhs,_=tree.nodeData(kn).node_and_node;const alu=unwrapGrouped(tree,alhs);if (tree.nodeTag(alu)==.identifier and std.mem.eql(u8,tree.getNodeSource(alu),var_name)) return true;},else=>{},}}}return false;}fn z69(tree:*const Ast,node:Ast.Node.Index,buf:*[2]Ast.Node.Index) ?[]const Ast.Node.Index {return switch (tree.nodeTag(node)) {.block_two,.block_two_semicolon=>blk:{const d=tree.nodeData(node).opt_node_and_opt_node;var n:usize=0;if (d[0].unwrap()) |s0|{buf[n]=s0;n += 1;}if (d[1].unwrap()) |s1|{buf[n]=s1;n += 1;}break :blk buf[0..n];},.block,.block_semicolon=>tree.extraDataSlice(tree.nodeData(node).extra_range,Ast.Node.Index),else=>null,};}fn z267(tree:*const Ast,raw_stmt:Ast.Node.Index) bool {const u=unwrapGrouped(tree,raw_stmt);const tag=tree.nodeTag(u);
if (tag == .@"return") return true;
var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,u,&sbuf)) |stmts| {if (stmts.len > 0) {return z267(tree,stmts[stmts.len - 1]);}}return false;}fn z206(tree:*const Ast,stmt_node:Ast.Node.Index,var_name:[]const u8) bool {const fi=tree.fullIf(unwrapGrouped(tree,stmt_node)) orelse return false;if (fi.ast.else_expr!=.none) return false;if (!z267(tree,fi.ast.then_expr)) return false;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);const ctag=tree.nodeTag(cond_u);if (ctag==.greater_or_equal or ctag==.greater_than) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const clhs_u=unwrapGrouped(tree,clhs);const crhs_u=unwrapGrouped(tree,crhs);if (tree.nodeTag(clhs_u)==.identifier and std.mem.eql(u8,tree.getNodeSource(clhs_u),var_name) and isNonNegLitNode(tree,crhs_u)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,crhs_u)) orelse return false;return if (ctag==.greater_or_equal) (lv<=64) else (lv < 64);}}return false;}fn z209(tree:*const Ast,stmt_node:Ast.Node.Index,var_name:[]const u8) bool {const fi=tree.fullIf(unwrapGrouped(tree,stmt_node)) orelse return false;if (fi.ast.else_expr!=.none) return false;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);
const ctag=tree.nodeTag(cond_u);if (ctag!=.greater_than and ctag!=.greater_or_equal) return false;const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const clhs_u=unwrapGrouped(tree,clhs);const crhs_u=unwrapGrouped(tree,crhs);if (tree.nodeTag(clhs_u)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(clhs_u),var_name)) return false;if (!isNonNegLitNode(tree,crhs_u)) return false;const l_cond=parseNonNegIntOrCharLit(trimSrc(tree,crhs_u)) orelse return false;if (l_cond > 64) return false;var assign_n=unwrapGrouped(tree,fi.ast.then_expr);var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,assign_n,&sbuf)) |stmts| {if (stmts.len!=1) return false;assign_n=unwrapGrouped(tree,stmts[0]);}if (tree.nodeTag(assign_n)!=.assign) return false;const alhs,const arhs=tree.nodeData(assign_n).node_and_node;const alu=unwrapGrouped(tree,alhs);const aru=unwrapGrouped(tree,arhs);if (tree.nodeTag(alu)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(alu),var_name)) return false;if (!isNonNegLitNode(tree,aru)) return false;const l_val=parseNonNegIntOrCharLit(trimSrc(tree,aru)) orelse return false;return l_val==l_cond and l_val<=64;}fn z120(sem:*const SemanticIndex,idx_expr:Ast.Node.Index) bool {
const tree=sem.tree;const u=unwrapGrouped(tree,idx_expr);if (tree.nodeTag(u)==.mul_wrap) {const ml,const mr=tree.nodeData(u).node_and_node;const mlu=unwrapGrouped(tree,ml);const mru=unwrapGrouped(tree,mr);if (tree.nodeTag(mlu)==.sub_wrap and isNonNegLitNode(tree,mru)) {const sl,const sr=tree.nodeData(mlu).node_and_node;const slu=unwrapGrouped(tree,sl);const sru=unwrapGrouped(tree,sr);if (isNonNegLitNode(tree,slu) and tree.nodeTag(sru)==.identifier) {const k1=parseNonNegIntOrCharLit(trimSrc(tree,slu)) orelse return false;const k2=parseNonNegIntOrCharLit(trimSrc(tree,mru)) orelse return false;const ri=sem.resolveIdent(tree.firstToken(sru),tree.getNodeSource(sru)) orelse return false;if (ri.shadowed or ri.is_param or !ri.decl.is_const) return false;const hi_b=z7(sem,ri.decl.decl_node) orelse return false;return hi_b>=1 and (hi_b - 1)<=k1 and (k1 * k2) < 64;}}return false;}if (tree.nodeTag(u)!=.identifier) return false;const use_tok=tree.firstToken(u);const name=tree.getNodeSource(u);const ri=sem.resolveIdent(use_tok,name) orelse return false;if (ri.shadowed) return false;if (!ri.is_param and ri.decl.is_const) {if (z7(sem,ri.decl.decl_node)) |hi_b| {return hi_b<=64;}
if (z5(sem,u,0)) |mv| {return mv < 64;}return false;}const f_scope=sem.enclosingFn(use_tok) orelse return false;if (z103(tree,name,f_scope.body_first_tok,f_scope.body_last_tok,false,true)) return false;var p=sem.parents[@intFromEnum(u)];while (p!=0) :(p=sem.parents[p]) {const pnode:Ast.Node.Index=@enumFromInt(p);var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,pnode,&sbuf)) |stmts| {for (stmts) |st| {const st_last=tree.lastToken(st);if (st_last>=use_tok) break;if (z206(tree,st,name)) {if (!z103(tree,name,st_last + 1,f_scope.body_last_tok,true,true)) {return true;}}}}if (tree.fullWhile(pnode)) |wi| {const body_first=tree.firstToken(wi.ast.then_expr);const body_last=tree.lastToken(wi.ast.then_expr);if (use_tok>=body_first and use_tok<=body_last and wi.ast.else_expr==.none) {if (!z103(tree,name,body_first,body_last,true,true)) {const wcond=unwrapGrouped(tree,wi.ast.cond_expr);if (tree.nodeTag(wcond)==.less_than) {const wlhs,const wrhs=tree.nodeData(wcond).node_and_node;const wlhs_u=unwrapGrouped(tree,wlhs);const wrhs_u=unwrapGrouped(tree,wrhs);if (tree.nodeTag(wlhs_u)==.identifier and std.mem.eql(u8,tree.getNodeSource(wlhs_u),name)) {if (isNonNegLitNode(tree,wrhs_u)) {
if (parseNonNegIntOrCharLit(trimSrc(tree,wrhs_u))) |wb| {if (wb<=64) return true;}} else if (tree.nodeTag(wrhs_u)==.identifier) {const bname=tree.getNodeSource(wrhs_u);if (sem.resolveIdent(tree.firstToken(wrhs_u),bname)) |bri| {if (!bri.shadowed and !bri.is_param and isUnsignedIntAtLeast2(sem.canonType(bri.decl.ty_str)) and
!z103(tree,bname,f_scope.body_first_tok,f_scope.body_last_tok,false,true)) {var bp=sem.parents[p];while (bp!=0) :(bp=sem.parents[bp]) {var bsbuf:[2]Ast.Node.Index=undefined;if (z69(tree,@enumFromInt(bp),&bsbuf)) |bstmts| {for (bstmts) |bst| {const bst_last=tree.lastToken(bst);if (bst_last>=tree.firstToken(pnode)) break;if (z209(tree,bst,bname)) {if (!z103(tree,bname,bst_last + 1,tree.lastToken(pnode),true,true)) {return true;}}}}}}}}}}}}}}return false;}fn z62(tree:*const Ast,raw_node:Ast.Node.Index) ?[]const u8 {var u=unwrapGrouped(tree,raw_node);while (true) {const tag=tree.nodeTag(u);if (tag==.identifier) return tree.getNodeSource(u);if (tag==.field_access or tag==.unwrap_optional) {u=unwrapGrouped(tree,tree.nodeData(u).node_and_token[0]);} else if (tag==.deref) {u=unwrapGrouped(tree,tree.nodeData(u).node);} else return null;}}fn isLoopAstTag(tag:Ast.Node.Tag) bool {return switch (tag) {
.@"while", .while_simple, .while_cont, .@"for", .for_simple => true, else => false, }; }
fn z90(tree:*const Ast,var_name:[]const u8,start_tok:Ast.TokenIndex,end_tok:Ast.TokenIndex,) bool {if (start_tok > end_tok) return false;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < start_tok or kl > end_tok) continue;if (tree.nodeTag(kn)==.address_of) {const sub=unwrapGrouped(tree,tree.nodeData(kn).node);if (z62(tree,sub)) |bname| {if (std.mem.eql(u8,bname,var_name)) return true;}}}return false;}fn z159(name:[]const u8) bool {
return std.mem.eql(u8, name, "@memcpy") or
std.mem.eql(u8, name, "@memset") or
std.mem.eql(u8, name, "@atomicStore") or
std.mem.eql(u8, name, "@atomicRmw") or
std.mem.eql(u8, name, "@cmpxchgWeak") or
std.mem.eql(u8, name, "@cmpxchgStrong"); }
fn z93(tree:*const Ast,expr_a_src:[]const u8,expr_b_src:[]const u8,base_a:[]const u8,base_b:[]const u8,operand_may_alias:bool,scan_start_tok:Ast.TokenIndex,scan_end_tok:Ast.TokenIndex,skip_start_tok:Ast.TokenIndex,skip_end_tok:Ast.TokenIndex,direct_assign_node:?Ast.Node.Index,) bool {if (scan_start_tok > scan_end_tok) return false;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < scan_start_tok or kf > scan_end_tok) continue;if (skip_start_tok<=skip_end_tok and kf>=skip_start_tok and kl<=skip_end_tok) continue;if (direct_assign_node) |da| {if (kn==da) continue;}const ktag=tree.nodeTag(kn);switch (ktag) {.call,.call_comma,.call_one,.call_one_comma=>return true,.builtin_call,.builtin_call_comma,.builtin_call_two,.builtin_call_two_comma=>{const bname=tree.tokenSlice(tree.nodeMainToken(kn));if (z159(bname)) return true;},.address_of=>{if (operand_may_alias) return true;const sub=unwrapGrouped(tree,tree.nodeData(kn).node);const ss=trimSrc(tree,sub);if (std.mem.eql(u8,ss,expr_a_src) or std.mem.eql(u8,ss,expr_b_src) or
std.mem.eql(u8,ss,base_a) or std.mem.eql(u8,ss,base_b)) return true;if (z62(tree,sub)) |bname| {if (std.mem.eql(u8,bname,base_a) or std.mem.eql(u8,bname,base_b)) return true;}},.assign,.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_shl,.assign_shl_sat,.assign_shr,.assign_bit_and,.assign_bit_or,.assign_bit_xor,=> {const alhs,_=tree.nodeData(kn).node_and_node;const alu=unwrapGrouped(tree,alhs);if (operand_may_alias and tree.nodeTag(alu)!=.identifier) return true;const ls=trimSrc(tree,alu);if (std.mem.eql(u8,ls,expr_a_src) or std.mem.eql(u8,ls,expr_b_src) or
std.mem.eql(u8,ls,base_a) or std.mem.eql(u8,ls,base_b)) return true;if (z62(tree,alu)) |lhs_base| {if (std.mem.eql(u8,lhs_base,base_a) or std.mem.eql(u8,lhs_base,base_b)) {return true;}}},else=>{},}}return false;}fn z30(tree:*const Ast,raw_cond:Ast.Node.Index,a_src:[]const u8,b_src:[]const u8,) bool {const cond_u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(cond_u);if (ctag==.bool_or) {const l,const r=tree.nodeData(cond_u).node_and_node;return z30(tree,l,a_src,b_src) or
z30(tree,r,a_src,b_src);}if (ctag==.greater_than or ctag==.greater_or_equal) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const ls=trimSrc(tree,unwrapGrouped(tree,clhs));const rs=trimSrc(tree,unwrapGrouped(tree,crhs));if (std.mem.eql(u8,ls,b_src) and std.mem.eql(u8,rs,a_src)) return true;}if (ctag==.less_than or ctag==.less_or_equal) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const ls=trimSrc(tree,unwrapGrouped(tree,clhs));const rs=trimSrc(tree,unwrapGrouped(tree,crhs));if (std.mem.eql(u8,ls,a_src) and std.mem.eql(u8,rs,b_src)) return true;}return false;}fn z31(tree:*const Ast,raw_cond:Ast.Node.Index,a_src:[]const u8,b_src:[]const u8,) bool {const cond_u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(cond_u);if (ctag==.bool_and) {const l,const r=tree.nodeData(cond_u).node_and_node;return z31(tree,l,a_src,b_src) or
z31(tree,r,a_src,b_src);}if (ctag==.less_or_equal or ctag==.less_than) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const ls=trimSrc(tree,unwrapGrouped(tree,clhs));const rs=trimSrc(tree,unwrapGrouped(tree,crhs));if (std.mem.eql(u8,ls,b_src) and std.mem.eql(u8,rs,a_src)) return true;}if (ctag==.greater_or_equal or ctag==.greater_than) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const ls=trimSrc(tree,unwrapGrouped(tree,clhs));const rs=trimSrc(tree,unwrapGrouped(tree,crhs));if (std.mem.eql(u8,ls,a_src) and std.mem.eql(u8,rs,b_src)) return true;}return false;}fn z259(sem:*const SemanticIndex,guard_tok:Ast.TokenIndex,use_tok:Ast.TokenIndex,ident:[]const u8,) bool {const rg=sem.resolveIdent(guard_tok,ident) orelse return false;const ru=sem.resolveIdent(use_tok,ident) orelse return false;if (rg.shadowed or ru.shadowed) return false;return rg.decl.decl_first_tok==ru.decl.decl_first_tok;}fn z115(sem:*const SemanticIndex,use_node:Ast.Node.Index,a_node:Ast.Node.Index,b_node:Ast.Node.Index,) bool {const tree=sem.tree;const au=unwrapGrouped(tree,a_node);const bu=unwrapGrouped(tree,b_node);const a_src=trimSrc(tree,au);const b_src=trimSrc(tree,bu);
if (std.mem.eql(u8,a_src,b_src)) return false;const base_a=z62(tree,au) orelse return false;const base_b=z62(tree,bu) orelse return false;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return false;const ra_use=sem.resolveIdent(use_tok,base_a) orelse return false;const rb_use=sem.resolveIdent(use_tok,base_b) orelse return false;if (ra_use.shadowed or rb_use.shadowed) return false;const operand_may_alias=(tree.nodeTag(au)!=.identifier) or
(tree.nodeTag(bu)!=.identifier) or
ra_use.decl.is_global_or_container or
rb_use.decl.is_global_or_container;var stmt_node=use_node;var sp_cur=sem.parents[@intFromEnum(use_node)];while (sp_cur!=0) :(sp_cur=sem.parents[sp_cur]) {const sp_n:Ast.Node.Index=@enumFromInt(sp_cur);const sp_tag=tree.nodeTag(sp_n);
if (sp_tag == .block or sp_tag == .block_semicolon or sp_tag == .block_two or sp_tag == .block_two_semicolon or sp_tag == .@"if" or sp_tag == .if_simple or isLoopAstTag(sp_tag)) {
break;}stmt_node=sp_n;}const stmt_first_tok=tree.firstToken(stmt_node);const stmt_last_tok=tree.lastToken(stmt_node);var in_any_loop=false;{var lp=sem.parents[@intFromEnum(use_node)];while (lp!=0) :(lp=sem.parents[lp]) {if (isLoopAstTag(tree.nodeTag(@enumFromInt(lp)))) {in_any_loop=true;break;}}}if (in_any_loop) return false;if (z90(tree,base_a,f_scope.body_first_tok,stmt_last_tok)) return false;if (z90(tree,base_b,f_scope.body_first_tok,stmt_last_tok)) return false;const direct_assign_node:?Ast.Node.Index=if (tree.nodeTag(stmt_node)==.assign and
unwrapGrouped(tree,tree.nodeData(stmt_node).node_and_node[1])==unwrapGrouped(tree,use_node))
stmt_node
else
null;var p=sem.parents[@intFromEnum(use_node)];while (p!=0) :(p=sem.parents[p]) {const pnode:Ast.Node.Index=@enumFromInt(p);if (isLoopAstTag(tree.nodeTag(pnode))) return false;if (tree.fullIf(pnode)) |fi| {const then_f=tree.firstToken(fi.ast.then_expr);const then_l=tree.lastToken(fi.ast.then_expr);if (use_tok>=then_f and use_tok<=then_l) {const cond_f=tree.firstToken(fi.ast.cond_expr);if (z259(sem,cond_f,use_tok,base_a) and
z259(sem,cond_f,use_tok,base_b) and
z31(tree,fi.ast.cond_expr,a_src,b_src)) {if (!z93(tree,a_src,b_src,base_a,base_b,operand_may_alias,cond_f,stmt_last_tok,1,0,direct_assign_node,)) {return true;}}}}var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,pnode,&sbuf)) |stmts| {for (stmts) |st| {const st_last=tree.lastToken(st);if (st_last>=stmt_first_tok) break;if (tree.fullIf(unwrapGrouped(tree,st))) |sfi| {if (sfi.ast.else_expr==.none and z267(tree,sfi.ast.then_expr)) {const cond_f=tree.firstToken(sfi.ast.cond_expr);const exit_f=tree.firstToken(sfi.ast.then_expr);const exit_l=tree.lastToken(sfi.ast.then_expr);if (z259(sem,cond_f,use_tok,base_a) and
z259(sem,cond_f,use_tok,base_b) and
z30(tree,sfi.ast.cond_expr,a_src,b_src)) {if (!z93(tree,a_src,b_src,base_a,base_b,operand_may_alias,cond_f,stmt_last_tok,exit_f,exit_l,direct_assign_node,)) {return true;}}}}}}}return false;}fn z279(sem:*const SemanticIndex,raw_n:Ast.Node.Index,target_u:[]const u8) ?Ast.Node.Index {const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return null;
if (!std.mem.eql(u8, bc.name, "@as") or bc.params.len != 2) return null;
if (!std.mem.eql(u8, sem.canonType(trimSrc(tree, bc.params[0])), "i32")) return null;
const inner=unwrapGrouped(tree,bc.params[1]);if (isDestInferredCastBuiltin(tree,inner) or z42(tree,inner)) return null;const ity=exactStaticType(sem,inner,0) orelse return null;if (!std.mem.eql(u8,ity,target_u)) return null;return inner;}fn z266(tree:*const Ast,raw_stmt:Ast.Node.Index) bool {const u=unwrapGrouped(tree,raw_stmt);const tag=tree.nodeTag(u);
if (tag == .@"return" or tag == .@"continue" or tag == .@"break") return true;
var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,u,&sbuf)) |stmts| {if (stmts.len > 0) {return z266(tree,stmts[stmts.len - 1]);}}return false;}fn z24(tree:*const Ast,raw_cond:Ast.Node.Index,target_src:[]const u8,) ?struct{lo:u128,hi:u128} {const cond_u=unwrapGrouped(tree,raw_cond);if (tree.nodeTag(cond_u)!=.bool_and) return null;const l,const r=tree.nodeData(cond_u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const ltag=tree.nodeTag(lu);const rtag=tree.nodeTag(ru);if ((ltag==.greater_or_equal or ltag==.greater_than) and (rtag==.less_or_equal or rtag==.less_than)) {const ll,const lr=tree.nodeData(lu).node_and_node;const rl,const rr=tree.nodeData(ru).node_and_node;const lls=trimSrc(tree,unwrapGrouped(tree,ll));const rls=trimSrc(tree,unwrapGrouped(tree,rl));const lru=unwrapGrouped(tree,lr);const rru=unwrapGrouped(tree,rr);if (std.mem.eql(u8,lls,target_src) and std.mem.eql(u8,rls,target_src) and
isNonNegLitNode(tree,lru) and isNonNegLitNode(tree,rru)) {const lo_raw=parseNonNegIntOrCharLit(trimSrc(tree,lru)) orelse return null;const hi_raw=parseNonNegIntOrCharLit(trimSrc(tree,rru)) orelse return null;const lo_v:u128=if (ltag==.greater_or_equal) lo_raw else lo_raw + 1;if (rtag==.less_than and hi_raw==0) return null;const hi_v:u128=if (rtag==.less_or_equal) hi_raw else hi_raw - 1;if (lo_v<=hi_v) return .{ .lo=lo_v,.hi=hi_v};}}return null;}fn z251(sem:*const SemanticIndex,use_node:Ast.Node.Index,a_node:Ast.Node.Index,target_u:[]const u8,) struct{target_node:Ast.Node.Index,ref_decl_node:?Ast.Node.Index} {const tree=sem.tree;const au=unwrapGrouped(tree,a_node);if (tree.nodeTag(au)==.deref) {const ptr_n=unwrapGrouped(tree,tree.nodeData(au).node);if (tree.nodeTag(ptr_n)==.identifier) {const ref_name=tree.getNodeSource(ptr_n);var p=sem.parents[@intFromEnum(use_node)];while (p!=0) :(p=sem.parents[p]) {const pnode:Ast.Node.Index=@enumFromInt(p);var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,pnode,&sbuf)) |stmts| {if (stmts.len==2) {const s0=unwrapGrouped(tree,stmts[0]);if (tree.fullVarDecl(s0)) |vd| {const name_tok=vd.ast.mut_token + 1;
if (std.mem.eql(u8, tree.tokenSlice( vd.ast.mut_token), "const") and
std.mem.eql(u8,tree.tokenSlice(name_tok),ref_name)) {if (vd.ast.init_node.unwrap()) |init_n| {const iu=unwrapGrouped(tree,init_n);if (tree.nodeTag(iu)==.address_of) {const sub=unwrapGrouped(tree,tree.nodeData(iu).node);if (exactStaticType(sem,sub,0)) |sty| {if (std.mem.eql(u8,sty,target_u)) {return .{ .target_node=sub,.ref_decl_node=s0};}}}}}}}break;}}}}return .{ .target_node=au,.ref_decl_node=null};}fn z200(sem:*const SemanticIndex,addr_node:Ast.Node.Index,use_tok:Ast.TokenIndex) bool {const tree=sem.tree;const p1=sem.parents[@intFromEnum(addr_node)];if (p1==0) return false;const vd=tree.fullVarDecl(@enumFromInt(p1)) orelse return false;
if (!std.mem.eql(u8, tree.tokenSlice(vd.ast.mut_token), "const")) return false;
const p2=sem.parents[p1];if (p2==0) return false;const blk_n:Ast.Node.Index=@enumFromInt(p2);var sbuf:[2]Ast.Node.Index=undefined;const stmts=z69(tree,blk_n,&sbuf) orelse return false;if (stmts.len < 2 or stmts.len > 4 or unwrapGrouped(tree,stmts[0])!=@as(Ast.Node.Index,@enumFromInt(p1))) return false;const blk_f=tree.firstToken(blk_n);const blk_l=tree.lastToken(blk_n);return (use_tok < blk_f or use_tok > blk_l);}fn z91(sem:*const SemanticIndex,var_name:[]const u8,start_tok:Ast.TokenIndex,end_tok:Ast.TokenIndex,use_tok:Ast.TokenIndex,skip_node:?Ast.Node.Index,) bool {const tree=sem.tree;if (start_tok > end_tok) return false;const skip_f:Ast.TokenIndex=if (skip_node) |sn| tree.firstToken(sn) else 1;const skip_l:Ast.TokenIndex=if (skip_node) |sn| tree.lastToken(sn) else 0;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < start_tok or kl > end_tok) continue;if (skip_f<=skip_l and kf>=skip_f and kl<=skip_l) continue;if (tree.nodeTag(kn)==.address_of) {if (z200(sem,kn,use_tok)) continue;const sub=unwrapGrouped(tree,tree.nodeData(kn).node);if (z62(tree,sub)) |bname| {
if (std.mem.eql(u8,bname,var_name)) return true;}}}return false;}fn z8(sem:*const SemanticIndex,use_node:Ast.Node.Index,a_node:Ast.Node.Index,target_u:[]const u8,) ?struct{lo:u128,hi:u128} {const tree=sem.tree;const max_u=maxValueOfNarrowInt(target_u) orelse return null;const resolved=z251(sem,use_node,a_node,target_u);const tu=unwrapGrouped(tree,resolved.target_node);const t_src=trimSrc(tree,tu);var base_cand=tu;var opt_idx_ident:?[]const u8=null;if (tree.nodeTag(base_cand)==.array_access) {const arr_b,const arr_i=tree.nodeData(base_cand).node_and_node;base_cand=unwrapGrouped(tree,arr_b);var idx_u=unwrapGrouped(tree,arr_i);var b_ic_idx:[2]Ast.Node.Index=undefined;if (z283(tree,&b_ic_idx,idx_u)) |bc_idx| {
if (std.mem.eql(u8, bc_idx.name, "@intCast") and bc_idx.params.len == 1) {
idx_u=unwrapGrouped(tree,bc_idx.params[0]);}}if (tree.nodeTag(idx_u)==.identifier) {opt_idx_ident=tree.getNodeSource(idx_u);} else if (!isNonNegLitNode(tree,idx_u)) {return null;}}const base_t=z62(tree,base_cand) orelse return null;const idx_t=opt_idx_ident orelse base_t;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return null;const rt_use=sem.resolveIdent(use_tok,base_t) orelse return null;if (rt_use.shadowed) return null;if (tree.nodeTag(tu)==.identifier and z91(sem,base_t,f_scope.body_first_tok,f_scope.body_last_tok,use_tok,resolved.ref_decl_node)) return null;if (z91(sem,idx_t,f_scope.body_first_tok,f_scope.body_last_tok,use_tok,resolved.ref_decl_node)) return null;const operand_may_alias=(tree.nodeTag(tu)!=.identifier) or rt_use.decl.is_global_or_container;var stmt_node=use_node;var sp_cur=sem.parents[@intFromEnum(use_node)];while (sp_cur!=0) :(sp_cur=sem.parents[sp_cur]) {const sp_n:Ast.Node.Index=@enumFromInt(sp_cur);const sp_tag=tree.nodeTag(sp_n);
if (sp_tag == .block or sp_tag == .block_semicolon or sp_tag == .block_two or sp_tag == .block_two_semicolon or sp_tag == .@"if" or sp_tag == .if_simple or isLoopAstTag(sp_tag)) {
break;}stmt_node=sp_n;}const stmt_first_tok=tree.firstToken(stmt_node);const stmt_last_tok=tree.lastToken(stmt_node);const direct_assign_node:?Ast.Node.Index=if (tree.nodeTag(stmt_node)==.assign and
unwrapGrouped(tree,tree.nodeData(stmt_node).node_and_node[1])==unwrapGrouped(tree,use_node))
stmt_node
else
null;const ref_skip_f:Ast.TokenIndex=if (resolved.ref_decl_node) |rn| tree.firstToken(rn) else 1;const ref_skip_l:Ast.TokenIndex=if (resolved.ref_decl_node) |rn| tree.lastToken(rn) else 0;var p=sem.parents[@intFromEnum(use_node)];while (p!=0) :(p=sem.parents[p]) {const pnode:Ast.Node.Index=@enumFromInt(p);if (tree.fullIf(pnode)) |fi| {const then_f=tree.firstToken(fi.ast.then_expr);const then_l=tree.lastToken(fi.ast.then_expr);if (use_tok>=then_f and use_tok<=then_l) {const cond_f=tree.firstToken(fi.ast.cond_expr);if (z259(sem,cond_f,use_tok,base_t)) {if (z24(tree,fi.ast.cond_expr,t_src)) |bnds| {if (!z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,cond_f,stmt_last_tok,ref_skip_f,ref_skip_l,direct_assign_node,)) {return .{ .lo=bnds.lo,.hi=bnds.hi};}}}}}var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,pnode,&sbuf)) |stmts| {for (stmts) |st| {const st_last=tree.lastToken(st);if (st_last>=stmt_first_tok) break;if (tree.fullIf(unwrapGrouped(tree,st))) |sfi| {if (sfi.ast.else_expr==.none and z266(tree,sfi.ast.then_expr)) {const cond_u=unwrapGrouped(tree,sfi.ast.cond_expr);const ctag=tree.nodeTag(cond_u);if (ctag==.equal_equal or ctag==.greater_or_equal) {
const cl,const cr=tree.nodeData(cond_u).node_and_node;const cls=trimSrc(tree,unwrapGrouped(tree,cl));const cru=unwrapGrouped(tree,cr);if (std.mem.eql(u8,cls,t_src) and isNonNegLitNode(tree,cru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,cru))) |lv| {if (lv==max_u and max_u>=1) {const cond_f=tree.firstToken(sfi.ast.cond_expr);const exit_f=tree.firstToken(sfi.ast.then_expr);const exit_l=tree.lastToken(sfi.ast.then_expr);if (z259(sem,cond_f,use_tok,base_t)) {if (!z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,cond_f,exit_f - 1,ref_skip_f,ref_skip_l,direct_assign_node,) and !z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,exit_l + 1,stmt_last_tok,ref_skip_f,ref_skip_l,direct_assign_node,)) {return .{ .lo=0,.hi=max_u - 1};}}}}}}}}}}if (isLoopAstTag(tree.nodeTag(pnode))) return null;}return null;}fn z276(alloc:Allocator,sem:*const SemanticIndex,use_node:Ast.Node.Index,expr_n:Ast.Node.Index,target_u:[]const u8,) !?[]const u8 {const tree=sem.tree;const eu=unwrapGrouped(tree,expr_n);const max_u=maxValueOfNarrowInt(target_u) orelse return null;if (tree.nodeTag(eu)==.sub) {const lhs,const rhs=tree.nodeData(eu).node_and_node;if (z279(sem,lhs,target_u)) |a_in| {
if (z279(sem,rhs,target_u)) |b_in| {if (z115(sem,use_node,a_in,b_in) or z157(sem,use_node,a_in,b_in,target_u) or z204(sem,use_node,a_in,b_in,target_u)) {const a_s=try safeExprStr(alloc,tree,a_in);const b_s=try safeExprStr(alloc,tree,b_in);
return try std.fmt.allocPrint(alloc, "{s} - {s}", .{ a_s, b_s }); } }
const ru=unwrapGrouped(tree,rhs);if (isNonNegLitNode(tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,ru))) |lit_sub| {if (z8(sem,use_node,a_in,target_u)) |bnds| {if (bnds.lo>=lit_sub and (bnds.hi - lit_sub)<=max_u) {const a_s=try safeExprStr(alloc,tree,a_in);
return try std.fmt.allocPrint(alloc, "{s} - {s}", .{ a_s, trimSrc(tree, ru) }); } } } } } }
if (tree.nodeTag(eu)==.add) {const lhs,const rhs=tree.nodeData(eu).node_and_node;const lu=unwrapGrouped(tree,lhs);const ru=unwrapGrouped(tree,rhs);if (isNonNegLitNode(tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,ru))) |lit_add| {if (z279(sem,lhs,target_u)) |a_in| {if (z8(sem,use_node,a_in,target_u)) |bnds| {if (bnds.hi + lit_add<=max_u) {const a_s=try safeExprStr(alloc,tree,a_in);
return try std.fmt.allocPrint(alloc, "{s} + {s}", .{ a_s, trimSrc(tree, ru) }); } } }
if (tree.nodeTag(lu)==.sub) {const slhs,const srhs=tree.nodeData(lu).node_and_node;const sru=unwrapGrouped(tree,srhs);if (z279(sem,slhs,target_u)) |a_in| {if (isNonNegLitNode(tree,sru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,sru))) |lit_sub| {if (z8(sem,use_node,a_in,target_u)) |bnds| {if (bnds.lo>=lit_sub and (bnds.hi - lit_sub) + lit_add<=max_u) {const a_s=try safeExprStr(alloc,tree,a_in);
return try std.fmt.allocPrint(alloc, "({s} - {s}) + {s}", .{ a_s, trimSrc(tree, sru), trimSrc(tree, ru) }); } } } } } } } } }
var b_rem:[2]Ast.Node.Index=undefined;if (z283(tree,&b_rem,eu)) |bc_rem| {
if (std.mem.eql(u8, bc_rem.name, "@rem") and bc_rem.params.len == 2) {
const p0=unwrapGrouped(tree,bc_rem.params[0]);const p1=unwrapGrouped(tree,bc_rem.params[1]);if (!isAsBuiltinCallNode(tree,p1) and !isDestInferredCastBuiltin(tree,p1) and !z42(tree,p1)) {if (exactStaticType(sem,p1,0)) |y_ty| {if (std.mem.eql(u8,y_ty,target_u)) {var b_as:[2]Ast.Node.Index=undefined;if (z283(tree,&b_as,p0)) |bc_as| {
if (std.mem.eql(u8, bc_as.name, "@as") and bc_as.params.len == 2 and
std.mem.eql(u8, sem.canonType(trimSrc(tree, bc_as.params[0])), "i32")) {
const x_in=unwrapGrouped(tree,bc_as.params[1]);if (!isDestInferredCastBuiltin(tree,x_in) and !z42(tree,x_in)) {if (exactStaticType(sem,x_in,0)) |x_ty| {if (std.mem.eql(u8,x_ty,target_u)) {const x_s=try safeExprStr(alloc,tree,x_in);const y_s=try safeExprStr(alloc,tree,p1);
return try std.fmt.allocPrint(alloc, "{s} % {s}", .{ x_s, y_s });
} else if ((std.mem.eql(u8, x_ty, "u8") or std.mem.eql(u8, x_ty, "u16")) and isStrictValueSubtype(target_u, x_ty)) {
const x_s=try safeExprStr(alloc,tree,x_in);const y_s=try safeExprStr(alloc,tree,p1);
return try std.fmt.allocPrint(alloc, "@truncate({s} % {s})", .{ x_s, y_s }); } } } } } } } } } }
return null;}fn z26(tree:*const Ast,raw_node:Ast.Node.Index,target_src:[]const u8,lo_out:*?u128,hi_out:*?u128,) void {const u=unwrapGrouped(tree,raw_node);const tag=tree.nodeTag(u);if (tag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;z26(tree,l,target_src,lo_out,hi_out);z26(tree,r,target_src,lo_out,hi_out);return;}if (tag==.greater_or_equal or tag==.greater_than or tag==.less_or_equal or tag==.less_than) {const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const ls=trimSrc(tree,lu);const rs=trimSrc(tree,ru);if (std.mem.eql(u8,ls,target_src) and isNonNegLitNode(tree,ru)) {if (parseNonNegIntOrCharLit(rs)) |lv| {if (tag==.greater_or_equal) {lo_out.*=if (lo_out.*) |cur| @max(cur,lv) else lv;} else if (tag==.greater_than) {lo_out.*=if (lo_out.*) |cur| @max(cur,lv + 1) else (lv + 1);} else if (tag==.less_or_equal) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv) else lv;} else if (tag==.less_than and lv>=1) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv - 1) else (lv - 1);}}} else if (std.mem.eql(u8,rs,target_src) and isNonNegLitNode(tree,lu)) {if (parseNonNegIntOrCharLit(ls)) |lv| {if (tag==.less_or_equal) {
lo_out.*=if (lo_out.*) |cur| @max(cur,lv) else lv;} else if (tag==.less_than) {lo_out.*=if (lo_out.*) |cur| @max(cur,lv + 1) else (lv + 1);} else if (tag==.greater_or_equal) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv) else lv;} else if (tag==.greater_than and lv>=1) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv - 1) else (lv - 1);}}}}}fn z22(tree:*const Ast,raw_cond:Ast.Node.Index,target_src:[]const u8,) ?struct{lo:u128,hi:u128} {const cond_u=unwrapGrouped(tree,raw_cond);if (tree.nodeTag(cond_u)!=.bool_and) return null;var lo_opt:?u128=null;var hi_opt:?u128=null;z26(tree,cond_u,target_src,&lo_opt,&hi_opt);if (lo_opt) |lo_v| {if (hi_opt) |hi_v| {if (lo_v<=hi_v) return .{ .lo=lo_v,.hi=hi_v};}}return null;}fn z25(tree:*const Ast,raw_node:Ast.Node.Index,target_src:[]const u8,lo_out:*?u128,hi_out:*?u128,) void {const u=unwrapGrouped(tree,raw_node);const tag=tree.nodeTag(u);if (tag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;z25(tree,l,target_src,lo_out,hi_out);z25(tree,r,target_src,lo_out,hi_out);return;}if (tag==.less_than or tag==.less_or_equal or tag==.greater_than or tag==.greater_or_equal) {const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);
const ru=unwrapGrouped(tree,r);const ls=trimSrc(tree,lu);const rs=trimSrc(tree,ru);if (std.mem.eql(u8,ls,target_src) and isNonNegLitNode(tree,ru)) {if (parseNonNegIntOrCharLit(rs)) |lv| {if (tag==.less_than) {lo_out.*=if (lo_out.*) |cur| @max(cur,lv) else lv;} else if (tag==.less_or_equal) {lo_out.*=if (lo_out.*) |cur| @max(cur,lv + 1) else (lv + 1);} else if (tag==.greater_than) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv) else lv;} else if (tag==.greater_or_equal and lv>=1) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv - 1) else (lv - 1);}}} else if (std.mem.eql(u8,rs,target_src) and isNonNegLitNode(tree,lu)) {if (parseNonNegIntOrCharLit(ls)) |lv| {if (tag==.greater_than) {lo_out.*=if (lo_out.*) |cur| @max(cur,lv) else lv;} else if (tag==.greater_or_equal) {lo_out.*=if (lo_out.*) |cur| @max(cur,lv + 1) else (lv + 1);} else if (tag==.less_than) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv) else lv;} else if (tag==.less_or_equal and lv>=1) {hi_out.*=if (hi_out.*) |cur| @min(cur,lv - 1) else (lv - 1);}}}}}fn z23(tree:*const Ast,raw_cond:Ast.Node.Index,target_src:[]const u8,) ?struct{lo:u128,hi:u128} {const cond_u=unwrapGrouped(tree,raw_cond);if (tree.nodeTag(cond_u)!=.bool_or) return null;
var lo_opt:?u128=null;var hi_opt:?u128=null;z25(tree,cond_u,target_src,&lo_opt,&hi_opt);if (lo_opt) |lo_v| {if (hi_opt) |hi_v| {if (lo_v<=hi_v) return .{ .lo=lo_v,.hi=hi_v};}}return null;}fn z9(sem:*const SemanticIndex,use_node:Ast.Node.Index,a_node:Ast.Node.Index,target_u:[]const u8,) ?struct{lo:u128,hi:u128} {const tree=sem.tree;const max_u=maxValueOfNarrowInt(target_u) orelse return null;_=max_u;const resolved=z251(sem,use_node,a_node,target_u);const tu=unwrapGrouped(tree,resolved.target_node);const t_src=trimSrc(tree,tu);var base_cand=tu;var opt_idx_ident:?[]const u8=null;if (tree.nodeTag(base_cand)==.array_access) {const arr_b,const arr_i=tree.nodeData(base_cand).node_and_node;base_cand=unwrapGrouped(tree,arr_b);var idx_u=unwrapGrouped(tree,arr_i);var b_ic_idx:[2]Ast.Node.Index=undefined;if (z283(tree,&b_ic_idx,idx_u)) |bc_idx| {
if (std.mem.eql(u8, bc_idx.name, "@intCast") and bc_idx.params.len == 1) {
idx_u=unwrapGrouped(tree,bc_idx.params[0]);}}if (tree.nodeTag(idx_u)==.identifier) {opt_idx_ident=tree.getNodeSource(idx_u);} else if (!isNonNegLitNode(tree,idx_u)) {return null;}}const base_t=z62(tree,base_cand) orelse return null;const idx_t=opt_idx_ident orelse base_t;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return null;const rt_use=sem.resolveIdent(use_tok,base_t) orelse return null;if (rt_use.shadowed) return null;if (tree.nodeTag(tu)==.identifier and z91(sem,base_t,f_scope.body_first_tok,f_scope.body_last_tok,use_tok,resolved.ref_decl_node)) return null;if (z91(sem,idx_t,f_scope.body_first_tok,f_scope.body_last_tok,use_tok,resolved.ref_decl_node)) return null;const operand_may_alias=(tree.nodeTag(tu)!=.identifier) or rt_use.decl.is_global_or_container;var stmt_node=use_node;var sp_cur=sem.parents[@intFromEnum(use_node)];while (sp_cur!=0) :(sp_cur=sem.parents[sp_cur]) {const sp_n:Ast.Node.Index=@enumFromInt(sp_cur);const sp_tag=tree.nodeTag(sp_n);
if (sp_tag == .block or sp_tag == .block_semicolon or sp_tag == .block_two or sp_tag == .block_two_semicolon or sp_tag == .@"if" or sp_tag == .if_simple or isLoopAstTag(sp_tag)) {
break;}stmt_node=sp_n;}const stmt_first_tok=tree.firstToken(stmt_node);const stmt_last_tok=tree.lastToken(stmt_node);const direct_assign_node:?Ast.Node.Index=if (tree.nodeTag(stmt_node)==.assign and
unwrapGrouped(tree,tree.nodeData(stmt_node).node_and_node[1])==unwrapGrouped(tree,use_node))
stmt_node
else
null;const ref_skip_f:Ast.TokenIndex=if (resolved.ref_decl_node) |rn| tree.firstToken(rn) else 1;const ref_skip_l:Ast.TokenIndex=if (resolved.ref_decl_node) |rn| tree.lastToken(rn) else 0;var p=sem.parents[@intFromEnum(use_node)];while (p!=0) :(p=sem.parents[p]) {const pnode:Ast.Node.Index=@enumFromInt(p);if (tree.fullIf(pnode)) |fi| {const then_f=tree.firstToken(fi.ast.then_expr);const then_l=tree.lastToken(fi.ast.then_expr);if (use_tok>=then_f and use_tok<=then_l) {const cond_f=tree.firstToken(fi.ast.cond_expr);if (z259(sem,cond_f,use_tok,base_t) and
(std.mem.eql(u8,idx_t,base_t) or z259(sem,cond_f,use_tok,idx_t))) {if (z22(tree,fi.ast.cond_expr,t_src)) |bnds| {if (!z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,cond_f,stmt_last_tok,ref_skip_f,ref_skip_l,direct_assign_node,)) {return .{ .lo=bnds.lo,.hi=bnds.hi};}}}}}if (tree.fullWhile(pnode)) |wi| {const then_f=tree.firstToken(wi.ast.then_expr);const then_l=tree.lastToken(wi.ast.then_expr);if (use_tok>=then_f and use_tok<=then_l and wi.ast.else_expr==.none) {const cond_f=tree.firstToken(wi.ast.cond_expr);const cond_l=tree.lastToken(wi.ast.cond_expr);if (z259(sem,cond_f,use_tok,base_t) and
(std.mem.eql(u8,idx_t,base_t) or z259(sem,cond_f,use_tok,idx_t))) {if (z22(tree,wi.ast.cond_expr,t_src)) |bnds| {if (!z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,cond_f,cond_l,ref_skip_f,ref_skip_l,direct_assign_node,) and !z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,then_f,stmt_last_tok,ref_skip_f,ref_skip_l,direct_assign_node,)) {return .{ .lo=bnds.lo,.hi=bnds.hi};}}}}}var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,pnode,&sbuf)) |stmts| {for (stmts) |st| {const st_last=tree.lastToken(st);if (st_last>=stmt_first_tok) break;if (tree.fullIf(unwrapGrouped(tree,st))) |sfi| {if (sfi.ast.else_expr==.none and z266(tree,sfi.ast.then_expr)) {if (z23(tree,sfi.ast.cond_expr,t_src)) |bnds| {const cond_f=tree.firstToken(sfi.ast.cond_expr);const exit_f=tree.firstToken(sfi.ast.then_expr);const exit_l=tree.lastToken(sfi.ast.then_expr);if (z259(sem,cond_f,use_tok,base_t) and
(std.mem.eql(u8,idx_t,base_t) or z259(sem,cond_f,use_tok,idx_t))) {if (!z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,cond_f,exit_f - 1,ref_skip_f,ref_skip_l,direct_assign_node,) and !z93(tree,t_src,idx_t,base_t,idx_t,operand_may_alias,exit_l + 1,stmt_last_tok,ref_skip_f,ref_skip_l,direct_assign_node,)) {return .{ .lo=bnds.lo,.hi=bnds.hi};}}}}}}}if (isLoopAstTag(tree.nodeTag(pnode))) return null;}return null;}fn z277(alloc:Allocator,sem:*const SemanticIndex,use_node:Ast.Node.Index,expr_n:Ast.Node.Index,target_u:[]const u8,) !?[]const u8 {const tree=sem.tree;const eu=unwrapGrouped(tree,expr_n);const max_u=maxValueOfNarrowInt(target_u) orelse return null;if (tree.nodeTag(eu)==.sub) {const lhs,const rhs=tree.nodeData(eu).node_and_node;const ru=unwrapGrouped(tree,rhs);if (z279(sem,lhs,target_u)) |a_in| {if (isNonNegLitNode(tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,ru))) |lit_sub| {if (z9(sem,use_node,a_in,target_u)) |bnds| {if (bnds.lo>=lit_sub and (bnds.hi - lit_sub)<=max_u) {const a_s=try safeExprStr(alloc,tree,a_in);
return try std.fmt.allocPrint(alloc, "({s} - {s})", .{ a_s, trimSrc(tree, ru) }); } } } } } }
if (tree.nodeTag(eu)==.add) {const lhs,const rhs=tree.nodeData(eu).node_and_node;const lu=unwrapGrouped(tree,lhs);const ru=unwrapGrouped(tree,rhs);if (isNonNegLitNode(tree,ru) and tree.nodeTag(lu)==.sub) {if (parseNonNegIntOrCharLit(trimSrc(tree,ru))) |lit_add| {const slhs,const srhs=tree.nodeData(lu).node_and_node;const sru=unwrapGrouped(tree,srhs);if (z279(sem,slhs,target_u)) |a_in| {if (isNonNegLitNode(tree,sru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,sru))) |lit_sub| {if (z9(sem,use_node,a_in,target_u)) |bnds| {if (bnds.lo>=lit_sub and (bnds.hi - lit_sub) + lit_add<=max_u) {const a_s=try safeExprStr(alloc,tree,a_in);
return try std.fmt.allocPrint(alloc, "(({s} - {s}) + {s})", .{ a_s, trimSrc(tree, sru), trimSrc(tree, ru) }); } } } } } } } }
return null;}fn z32(tree:*const Ast,raw_cond:Ast.Node.Index,var_name:[]const u8,max_val:u128,) bool {const cond_u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(cond_u);if (ctag==.bool_or) {const l,const r=tree.nodeData(cond_u).node_and_node;return z32(tree,l,var_name,max_val) or
z32(tree,r,var_name,max_val);}if (ctag==.greater_than or ctag==.greater_or_equal) {const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const clhs_u=unwrapGrouped(tree,clhs);const crhs_u=unwrapGrouped(tree,crhs);if (tree.nodeTag(clhs_u)==.identifier and std.mem.eql(u8,tree.getNodeSource(clhs_u),var_name) and isNonNegLitNode(tree,crhs_u)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,crhs_u)) orelse return false;return if (ctag==.greater_than) (lv<=max_val) else (lv > 0 and (lv - 1)<=max_val);}}return false;}fn z207(tree:*const Ast,stmt_node:Ast.Node.Index,var_name:[]const u8,max_val:u128,) bool {const fi=tree.fullIf(unwrapGrouped(tree,stmt_node)) orelse return false;if (fi.ast.else_expr!=.none) return false;if (!z267(tree,fi.ast.then_expr)) return false;return z32(tree,fi.ast.cond_expr,var_name,max_val);}fn z208(tree:*const Ast,stmt_node:Ast.Node.Index,var_name:[]const u8,max_val:u128,) bool {const fi=tree.fullIf(unwrapGrouped(tree,stmt_node)) orelse return false;if (fi.ast.else_expr!=.none) return false;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);const ctag=tree.nodeTag(cond_u);if (ctag!=.greater_than and ctag!=.greater_or_equal) return false;
const clhs,const crhs=tree.nodeData(cond_u).node_and_node;const clhs_u=unwrapGrouped(tree,clhs);const crhs_u=unwrapGrouped(tree,crhs);if (tree.nodeTag(clhs_u)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(clhs_u),var_name)) return false;if (!isNonNegLitNode(tree,crhs_u)) return false;const l_cond=parseNonNegIntOrCharLit(trimSrc(tree,crhs_u)) orelse return false;if (l_cond > max_val) return false;var assign_n=unwrapGrouped(tree,fi.ast.then_expr);var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,assign_n,&sbuf)) |stmts| {if (stmts.len!=1) return false;assign_n=unwrapGrouped(tree,stmts[0]);}if (tree.nodeTag(assign_n)!=.assign) return false;const alhs,const arhs=tree.nodeData(assign_n).node_and_node;const alu=unwrapGrouped(tree,alhs);const aru=unwrapGrouped(tree,arhs);if (tree.nodeTag(alu)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(alu),var_name)) return false;if (!isNonNegLitNode(tree,aru)) return false;const l_val=parseNonNegIntOrCharLit(trimSrc(tree,aru)) orelse return false;return l_val==l_cond and l_val<=max_val;}fn z215(sem:*const SemanticIndex,raw_expr:Ast.Node.Index,max_val:u128,) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_expr);
if (tree.nodeTag(u)!=.identifier) return false;const use_tok=tree.firstToken(u);const name=tree.getNodeSource(u);const ri=sem.resolveIdent(use_tok,name) orelse return false;if (ri.shadowed) return false;const vty=exactStaticType(sem,u,0) orelse return false;if (!isUnsignedIntAtLeast2(vty)) return false;const f_scope=sem.enclosingFn(use_tok) orelse return false;if (z103(tree,name,f_scope.body_first_tok,f_scope.body_last_tok,false,true)) return false;var p=sem.parents[@intFromEnum(u)];while (p!=0) :(p=sem.parents[p]) {const pnode:Ast.Node.Index=@enumFromInt(p);if (isLoopAstTag(tree.nodeTag(pnode))) return false;var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,pnode,&sbuf)) |stmts| {for (stmts) |st| {const st_last=tree.lastToken(st);if (st_last>=use_tok) break;if (z207(tree,st,name,max_val) or
z208(tree,st,name,max_val)) {if (!z103(tree,name,st_last + 1,f_scope.body_last_tok,true,true)) {return true;}}}}}return false;}fn z156(sem:*const SemanticIndex,raw_expr:Ast.Node.Index,limit_exclusive:u128,) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_expr);if (tree.nodeTag(u)!=.identifier) return false;const use_tok=tree.firstToken(u);const name=tree.getNodeSource(u);const ri=sem.resolveIdent(use_tok,name) orelse return false;if (ri.shadowed) return false;if (!ri.is_param and ri.decl.is_const) {if (z7(sem,ri.decl.decl_node)) |hi_b| {return hi_b<=limit_exclusive;}return false;}const f_scope=sem.enclosingFn(use_tok) orelse return false;if (z91(sem,name,f_scope.body_first_tok,f_scope.body_last_tok,use_tok,null)) return false;var p=sem.parents[@intFromEnum(u)];while (p!=0) :(p=sem.parents[p]) {const pnode:Ast.Node.Index=@enumFromInt(p);if (tree.fullWhile(pnode)) |wi| {const body_first=tree.firstToken(wi.ast.then_expr);const body_last=tree.lastToken(wi.ast.then_expr);if (use_tok>=body_first and use_tok<=body_last and wi.ast.else_expr==.none) {if (!z103(tree,name,body_first,body_last,true,true)) {const wcond=unwrapGrouped(tree,wi.ast.cond_expr);
if (tree.nodeTag(wcond)==.less_than) {const wlhs,const wrhs=tree.nodeData(wcond).node_and_node;const wlhs_u=unwrapGrouped(tree,wlhs);const wrhs_u=unwrapGrouped(tree,wrhs);if (tree.nodeTag(wlhs_u)==.identifier and std.mem.eql(u8,tree.getNodeSource(wlhs_u),name) and isNonNegLitNode(tree,wrhs_u)) {if (parseNonNegIntOrCharLit(trimSrc(tree,wrhs_u))) |wb| {if (wb<=limit_exclusive) return true;}}}}}}}return false;}fn z216(sem:*const SemanticIndex,raw_expr:Ast.Node.Index,max_val:u128,) bool {if (z215(sem,raw_expr,max_val)) return true;return z156(sem,raw_expr,max_val + 1);}fn z246(ty:[]const u8) ?[]const u8 {
if (std.mem.eql(u8, ty, "i8")) return "u8";
if (std.mem.eql(u8, ty, "u8")) return "i8";
if (std.mem.eql(u8, ty, "i16")) return "u16";
if (std.mem.eql(u8, ty, "u16")) return "i16";
if (std.mem.eql(u8, ty, "i32")) return "u32";
if (std.mem.eql(u8, ty, "u32")) return "i32";
if (std.mem.eql(u8, ty, "i64")) return "u64";
if (std.mem.eql(u8, ty, "u64")) return "i64";
return null;}fn z82(ty:[]const u8) ?u16 {
if (std.mem.eql(u8, ty, "i8") or std.mem.eql(u8, ty, "u8")) return 8;
if (std.mem.eql(u8, ty, "i16") or std.mem.eql(u8, ty, "u16")) return 16;
if (std.mem.eql(u8, ty, "i32") or std.mem.eql(u8, ty, "u32")) return 32;
if (std.mem.eql(u8, ty, "i64") or std.mem.eql(u8, ty, "u64")) return 64;
return null;}fn z83(ty:[]const u8) ?[]const u8 {
if (std.mem.eql(u8, ty, "i8") or std.mem.eql(u8, ty, "u8")) return "u3";
if (std.mem.eql(u8, ty, "i16") or std.mem.eql(u8, ty, "u16")) return "u4";
if (std.mem.eql(u8, ty, "i32") or std.mem.eql(u8, ty, "u32")) return "u5";
if (std.mem.eql(u8, ty, "i64") or std.mem.eql(u8, ty, "u64")) return "u6";
return null;}fn z219(sem:*const SemanticIndex,raw_n:Ast.Node.Index,alt_ty:[]const u8,orig_ty:[]const u8,) ?Ast.Node.Index {const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);var b_as:[2]Ast.Node.Index=undefined;const bc_as=z283(tree,&b_as,u) orelse return null;
if (!std.mem.eql(u8, bc_as.name, "@as") or bc_as.params.len != 2) return null;
if (!std.mem.eql(u8,sem.canonType(trimSrc(tree,bc_as.params[0])),alt_ty)) return null;const in_bc=unwrapGrouped(tree,bc_as.params[1]);var b_bc:[2]Ast.Node.Index=undefined;const bc_inner=z283(tree,&b_bc,in_bc) orelse return null;
if (!std.mem.eql(u8, bc_inner.name, "@bitCast") or bc_inner.params.len != 1) return null;
const x_in=unwrapGrouped(tree,bc_inner.params[0]);if (isAsBuiltinCallNode(tree,x_in) or isDestInferredCastBuiltin(tree,x_in) or z42(tree,x_in)) return null;const x_ty=exactStaticType(sem,x_in,0) orelse return null;if (!std.mem.eql(u8,x_ty,orig_ty)) return null;return x_in;}fn z278(tag:Ast.Node.Tag) ?[]const u8 {return switch (tag) {
.bit_and => "&", .bit_or => "|", .bit_xor => "^", .add_wrap => "+%", .sub_wrap => "-%", .mul_wrap => "*%", else => null, }; }
fn z125(tree:*const Ast,parents:[]const u32,expr_ni:u32) bool {const out=z247(tree,parents,expr_ni);const p=parents[out];if (p==0) return false;const pn:Ast.Node.Index=@enumFromInt(p);if (tree.fullIf(pn)) |fi| {return @intFromEnum(fi.ast.cond_expr)==out;}if (tree.fullWhile(pn)) |fw| {return @intFromEnum(fw.ast.cond_expr)==out;}return switch (tree.nodeTag(pn)) {.bool_or,.bool_and,.bool_not=>true,else=>false,};}fn z202(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_id:Ast.Node.Index) bool {const tree=sem.tree;const iu=unwrapGrouped(tree,raw_id);if (tree.nodeTag(iu)!=.identifier) return false;if (!z173(sem,iu)) return false;const nm=tree.getNodeSource(iu);const ri=sem.resolveIdent(tree.firstToken(use_node),nm) orelse return false;if (ri.shadowed) return false;if (exactStaticType(sem,iu,0)) |ty| {
return std.mem.eql(u8, ty, "i32"); }
return false;}fn z86(alloc:Allocator,style_src:[]const u8,val:u128) ![]const u8 {
const s = std.mem.trim(u8, style_src, " \t\r\n");
if (s.len >= 3 and s[0] == '\'' and s[s.len - 1] == '\'') {
if (val == 9) return try alloc.dupe(u8, "'\\t'");
if (val == 10) return try alloc.dupe(u8, "'\\n'");
if (val == 13) return try alloc.dupe(u8, "'\\r'");
if (val >= 32 and val <= 126 and val != '\'' and val != '\\') {
return try std.fmt.allocPrint(alloc, "'{c}'", .{@as(u8, @intCast(val))}); } }
if (std.mem.startsWith(u8, s, "0x") or std.mem.startsWith(u8, s, "0X")) {
return try std.fmt.allocPrint(alloc, "0x{x}", .{val}); }
return try std.fmt.allocPrint(alloc, "{d}", .{val}); }
fn z142(sem:*const SemanticIndex,peeled_nodes:[]const bool,raw_n:Ast.Node.Index,wide_ty:[]const u8,depth:u8,) bool {if (depth > 16) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);const tag=tree.nodeTag(u);if (tag==.add or tag==.sub or tag==.add_wrap or tag==.sub_wrap) {const l,const r=tree.nodeData(u).node_and_node;return z142(sem,peeled_nodes,l,wide_ty,depth + 1) or
z142(sem,peeled_nodes,r,wide_ty,depth + 1);}if (z218(tree,u) or peeled_nodes[@intFromEnum(u)]) return false;if (!isAsBuiltinCallNode(tree,u) and !isDestInferredCastBuiltin(tree,u) and !z42(tree,u)) {if (exactStaticType(sem,u,0)) |ty| {if (std.mem.eql(u8,ty,wide_ty)) return true;}}if (tag==.mul or tag==.mul_wrap) {const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const l_pos_nz=isNonNegLitNode(tree,lu) and (parseNonNegIntOrCharLit(trimSrc(tree,lu)) orelse 0)>=1;const r_pos_nz=isNonNegLitNode(tree,ru) and (parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse 0)>=1;const l_neg_nz=blk_ln:{if (tree.nodeTag(lu)!=.negation) break :blk_ln false;const sub_l=unwrapGrouped(tree,tree.nodeData(lu).node);break :blk_ln isNonNegLitNode(tree,sub_l) and (parseNonNegIntOrCharLit(trimSrc(tree,sub_l)) orelse 0)>=1;};const r_neg_nz=blk_rn:{if (tree.nodeTag(ru)!=.negation) break :blk_rn false;const sub_r=unwrapGrouped(tree,tree.nodeData(ru).node);break :blk_rn isNonNegLitNode(tree,sub_r) and (parseNonNegIntOrCharLit(trimSrc(tree,sub_r)) orelse 0)>=1;};if ((l_pos_nz or l_neg_nz) and !peeled_nodes[@intFromEnum(ru)] and !z42(tree,ru)) {
if (exactStaticType(sem,ru,0)) |rty| {if (std.mem.eql(u8,rty,wide_ty)) return true;}}if ((r_pos_nz or r_neg_nz) and !peeled_nodes[@intFromEnum(lu)] and !z42(tree,lu)) {if (exactStaticType(sem,lu,0)) |lty| {if (std.mem.eql(u8,lty,wide_ty)) return true;}}}return false;}fn z92(sem:*const SemanticIndex,peeled_nodes:[]const bool,add_ni:u32,direct_peer:Ast.Node.Index,wide_ty:[]const u8,) bool {const tree=sem.tree;var root_add=add_ni;var guard:u8=0;while (guard < 16) :(guard += 1) {const out=z247(tree,sem.parents,root_add);const p=sem.parents[out];if (p==0) break;const ptag=tree.nodeTag(@enumFromInt(p));if (ptag==.add or ptag==.sub or ptag==.add_wrap or ptag==.sub_wrap) {root_add=p;} else {break;}}const s=z60(sem,root_add) orelse return false;if (s.kind==.outer_as_branch or !std.mem.eql(u8,s.ty,wide_ty)) return false;return z142(sem,peeled_nodes,direct_peer,wide_ty,0);}fn z226(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_n:Ast.Node.Index) ?Ast.Node.Index {const tree=sem.tree;const un0=unwrapGrouped(tree,raw_n);var b0:[2]Ast.Node.Index=undefined;var b1:[2]Ast.Node.Index=undefined;var b2:[2]Ast.Node.Index=undefined;var b3:[2]Ast.Node.Index=undefined;
const bc0=z283(tree,&b0,un0) orelse return null;
if (!std.mem.eql(u8, bc0.name, "@as") or bc0.params.len != 2) return null;
if (!std.mem.eql(u8, sem.canonType(trimSrc(tree, bc0.params[0])), "u8")) return null;
const bc1=z283(tree,&b1,unwrapGrouped(tree,bc0.params[1])) orelse return null;
if (!std.mem.eql(u8, bc1.name, "@bitCast") or bc1.params.len != 1) return null;
const bc2=z283(tree,&b2,unwrapGrouped(tree,bc1.params[0])) orelse return null;
if (!std.mem.eql(u8, bc2.name, "@as") or bc2.params.len != 2) return null;
if (!std.mem.eql(u8, sem.canonType(trimSrc(tree, bc2.params[0])), "i8")) return null;
const bc3=z283(tree,&b3,unwrapGrouped(tree,bc2.params[1])) orelse return null;
if (!std.mem.eql(u8, bc3.name, "@truncate") or bc3.params.len != 1) return null;
const id_n=unwrapGrouped(tree,bc3.params[0]);if (!z202(sem,use_node,id_n)) return null;return id_n;}fn z131(tree:*const Ast,parents:[]const u32,expr_ni:u32) bool {const out=z247(tree,parents,expr_ni);if (out!=expr_ni) return false;const p=parents[out];if (p==0) return false;const pn:Ast.Node.Index=@enumFromInt(p);if (tree.fullIf(pn)) |fi| return @intFromEnum(fi.ast.cond_expr)==out;if (tree.fullWhile(pn)) |fw| return @intFromEnum(fw.ast.cond_expr)==out;return false;}fn isSingleNonVolatileSignedIdentV35(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_id:Ast.Node.Index,want_ty:[]const u8) bool {const tree=sem.tree;const iu=unwrapGrouped(tree,raw_id);if (tree.nodeTag(iu)!=.identifier) return false;if (!z173(sem,iu)) return false;const nm=tree.getNodeSource(iu);const ri=sem.resolveIdent(tree.firstToken(use_node),nm) orelse return false;if (ri.shadowed) return false;if (exactStaticType(sem,iu,0)) |ty| {return std.mem.eql(u8,ty,want_ty);}return false;}fn z174(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_e:Ast.Node.Index) bool {const tree=sem.tree;const eu=unwrapGrouped(tree,raw_e);if (tree.nodeTag(eu)==.identifier) {return z202(sem,use_node,eu);}
if (tree.nodeTag(eu)==.array_access) {const arr_n,const idx_n=tree.nodeData(eu).node_and_node;const arru=unwrapGrouped(tree,arr_n);const idxu=unwrapGrouped(tree,idx_n);if (tree.nodeTag(arru)!=.identifier or !isNonNegLitNode(tree,idxu)) return false;if (!z173(sem,eu)) return false;const nm=tree.getNodeSource(arru);const ri=sem.resolveIdent(tree.firstToken(use_node),nm) orelse return false;if (ri.shadowed) return false;if (exactStaticType(sem,eu,0)) |ety| {
return std.mem.eql(u8, ety, "i32"); } }
return false;}fn z224(sem:*const SemanticIndex,raw_n:Ast.Node.Index) ?Ast.Node.Index {const tree=sem.tree;const un_z0=unwrapGrouped(tree,raw_n);var b0:[2]Ast.Node.Index=undefined;var b1:[2]Ast.Node.Index=undefined;var b2:[2]Ast.Node.Index=undefined;const bc0=z283(tree,&b0,un_z0) orelse return null;
if (!std.mem.eql(u8, bc0.name, "@as") or bc0.params.len != 2) return null;
if (!std.mem.eql(u8, sem.canonType(trimSrc(tree, bc0.params[0])), "usize")) return null;
const bc1=z283(tree,&b1,unwrapGrouped(tree,bc0.params[1])) orelse return null;
if (!std.mem.eql(u8, bc1.name, "@bitCast") or bc1.params.len != 1) return null;
const bc2=z283(tree,&b2,unwrapGrouped(tree,bc1.params[0])) orelse return null;
if (!std.mem.eql(u8, bc2.name, "@as") or bc2.params.len != 2) return null;
if (!std.mem.eql(u8, sem.canonType(trimSrc(tree, bc2.params[0])), "isize")) return null;
return unwrapGrouped(tree,bc2.params[1]);}fn z80(sem:*const SemanticIndex,raw_ty:[]const u8) ?u128 {
const elem_ty = sem.canonType(std.mem.trim(u8, raw_ty, " \t\r\n"));
if (std.mem.eql(u8, elem_ty, "u8") or std.mem.eql(u8, elem_ty, "i8") or std.mem.eql(u8, elem_ty, "bool")) return 1;
if (std.mem.eql(u8, elem_ty, "u16") or std.mem.eql(u8, elem_ty, "i16") or std.mem.eql(u8, elem_ty, "f16")) return 2;
if (std.mem.eql(u8, elem_ty, "u32") or std.mem.eql(u8, elem_ty, "i32") or std.mem.eql(u8, elem_ty, "f32")) return 4;
if (std.mem.eql(u8, elem_ty, "u64") or std.mem.eql(u8, elem_ty, "i64") or std.mem.eql(u8, elem_ty, "f64") or std.mem.eql(u8, elem_ty, "usize") or std.mem.eql(u8, elem_ty, "isize")) return 8;
if (std.mem.startsWith(u8, elem_ty, "*") or std.mem.startsWith(u8, elem_ty, "?*") or std.mem.startsWith(u8, elem_ty, "[*]") or std.mem.startsWith(u8, elem_ty, "?[*]") or std.mem.startsWith(u8, elem_ty, "[*:") or std.mem.startsWith(u8, elem_ty, "?[*:")) return 8;
return null;}fn z248(sem:*const SemanticIndex,raw_aty:[]const u8) ?u128 {
const aty = std.mem.trim(u8, raw_aty, " \t\r\n");
if (aty.len < 4 or aty[0] != '[') return null;
const rb = std.mem.indexOfScalar(u8, aty, ']') orelse return null;
const inside=aty[1..rb];
if (inside.len == 0 or inside[0] == '*') return null;
const has_sent = std.mem.indexOfScalar(u8, inside, ':') != null;
const len_part = if (std.mem.indexOfScalar(u8, inside, ':')) |ci| inside[0..ci] else inside;
const n_elem = parseNonNegIntOrCharLit(std.mem.trim(u8, len_part, " \t")) orelse return null;
if (n_elem < 1 or n_elem > 0x0FFF_FFFF) return null;const elem_sz=z80(sem,aty[rb + 1 ..]) orelse return null;const total_slots:u128=n_elem + (if (has_sent) @as(u128,1) else 0);return total_slots * elem_sz;}fn z107(sem:*const SemanticIndex,arr_e:Ast.Node.Index) ?u128 {const tree=sem.tree;if (tree.nodeTag(arr_e)!=.identifier) return null;const ri=sem.resolveIdent(tree.firstToken(arr_e),tree.getNodeSource(arr_e)) orelse return null;if (ri.shadowed or ri.is_param or ri.decl.init_node==0) return null;const init_u=unwrapGrouped(tree,@enumFromInt(ri.decl.init_node));var abuf:[2]Ast.Node.Index=undefined;const fai=tree.fullArrayInit(&abuf,init_u) orelse return null;if (fai.ast.elements.len < 1 or fai.ast.elements.len > 0x0FFF_FFFF) return null;const ty_n=fai.ast.type_expr.unwrap() orelse return null;
const tsrc = std.mem.trim(u8, trimSrc(tree, ty_n), " \t\r\n");
if (tsrc.len < 4 or tsrc[0] != '[') return null;
const rb = std.mem.indexOfScalar(u8, tsrc, ']') orelse return null;
const inside=tsrc[1..rb];
const has_sent = std.mem.indexOfScalar(u8, inside, ':') != null;
const len_part = std.mem.trim(u8, if (std.mem.indexOfScalar(u8, inside, ':')) |ci| inside[0..ci] else inside, " \t");
const n_elem: u128 = if (std.mem.eql(u8, len_part, "_"))
@as(u128,fai.ast.elements.len)
else
(parseNonNegIntOrCharLit(len_part) orelse return null);if (n_elem < 1 or n_elem > 0x0FFF_FFFF) return null;const elem_sz=z80(sem,tsrc[rb + 1 ..]) orelse return null;return (n_elem + (if (has_sent) @as(u128,1) else 0)) * elem_sz;}fn z121(sem:*const SemanticIndex,raw_n:Ast.Node.Index) bool {const tree=sem.tree;const nu=unwrapGrouped(tree,raw_n);var b0:[2]Ast.Node.Index=undefined;var b1:[2]Ast.Node.Index=undefined;const bc0=z283(tree,&b0,nu) orelse return false;
if (!std.mem.eql(u8, bc0.name, "@sizeOf") or bc0.params.len != 1) return false;
const p0=unwrapGrouped(tree,bc0.params[0]);if (z283(tree,&b1,p0)) |bc1| {
if (!std.mem.eql(u8, bc1.name, "@TypeOf") or bc1.params.len != 1) return false;
const e0=unwrapGrouped(tree,bc1.params[0]);if (exactStaticType(sem,e0,0)) |ety| {if (z80(sem,ety)) |sz| return sz>=1 and sz<=0x10_0000;if (z248(sem,ety)) |asz| return asz>=1 and asz<=0x10_0000;}if (z107(sem,e0)) |isz| {return isz>=1 and isz<=0x10_0000;}return false;}const p0_src=trimSrc(tree,p0);if (z80(sem,p0_src)) |sz| return sz>=1 and sz<=0x10_0000;if (z248(sem,p0_src)) |asz| return asz>=1 and asz<=0x10_0000;return false;}fn z119(sem:*const SemanticIndex,raw_rhs:Ast.Node.Index) bool {const tree=sem.tree;const ru=unwrapGrouped(tree,raw_rhs);if (isNonNegLitNode(tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,ru))) |kv| {return kv>=1 and kv<=0x7FFF_FFFF;}return false;}var b0:[2]Ast.Node.Index=undefined;var b1:[2]Ast.Node.Index=undefined;if (z283(tree,&b0,ru)) |bc0| {
if (std.mem.eql(u8, bc0.name, "@sizeOf") and bc0.params.len == 1) {
const arg0=unwrapGrouped(tree,bc0.params[0]);if (z283(tree,&b1,arg0)) |bc1| {
if (!std.mem.eql(u8, bc1.name, "@TypeOf") or bc1.params.len != 1) return false;
const arr_e=unwrapGrouped(tree,bc1.params[0]);const max_b=(if (exactStaticType(sem,arr_e,0)) |aty|
z248(sem,aty)
else
null) orelse (z107(sem,arr_e) orelse return false);return max_b>=1 and max_b<=0x7FFF_FFFF;}const atag=tree.nodeTag(arg0);if (atag==.array_type or atag==.array_type_sentinel) {const max_b=z248(sem,trimSrc(tree,arg0)) orelse return false;return max_b>=1 and max_b<=0x7FFF_FFFF;}return false;}}if (tree.nodeTag(ru)==.div) {const dl,const dr=tree.nodeData(ru).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);var bl0:[2]Ast.Node.Index=undefined;var bl1:[2]Ast.Node.Index=undefined;var br0:[2]Ast.Node.Index=undefined;var br1:[2]Ast.Node.Index=undefined;const bcl0=z283(tree,&bl0,dlu) orelse return false;const bcr0=z283(tree,&br0,dru) orelse return false;
if (!std.mem.eql(u8, bcl0.name, "@sizeOf") or bcl0.params.len != 1) return false;
if (!std.mem.eql(u8, bcr0.name, "@sizeOf") or bcr0.params.len != 1) return false;
const bcl1=z283(tree,&bl1,unwrapGrouped(tree,bcl0.params[0])) orelse return false;const bcr1=z283(tree,&br1,unwrapGrouped(tree,bcr0.params[0])) orelse return false;
if (!std.mem.eql(u8, bcl1.name, "@TypeOf") or bcl1.params.len != 1) return false;
if (!std.mem.eql(u8, bcr1.name, "@TypeOf") or bcr1.params.len != 1) return false;
const arr_e=unwrapGrouped(tree,bcl1.params[0]);const sub_e=unwrapGrouped(tree,bcr1.params[0]);if (tree.nodeTag(sub_e)!=.array_access) return false;const sub_arr,const sub_idx=tree.nodeData(sub_e).node_and_node;const sub_idxu=unwrapGrouped(tree,sub_idx);if (!isNonNegLitNode(tree,sub_idxu) or (parseNonNegIntOrCharLit(trimSrc(tree,sub_idxu)) orelse 1)!=0) return false;if (!std.mem.eql(u8,trimSrc(tree,arr_e),trimSrc(tree,unwrapGrouped(tree,sub_arr)))) return false;return z119(sem,dlu);}return false;}fn z175(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_e:Ast.Node.Index,want_sty:[]const u8) bool {const tree=sem.tree;const eu=unwrapGrouped(tree,raw_e);if (tree.nodeTag(eu)==.identifier) {return isSingleNonVolatileSignedIdentV35(sem,use_node,eu,want_sty);}const etag=tree.nodeTag(eu);if (etag==.add or etag==.sub) {const al,const ar=tree.nodeData(eu).node_and_node;return isSingleNonVolatileSignedIdentV35(sem,use_node,al,want_sty) and isSingleNonVolatileSignedIdentV35(sem,use_node,ar,want_sty);}return false;}fn z88(a:Allocator,tree:*const Ast,raw_e:Ast.Node.Index) ![]const u8 {const eu=unwrapGrouped(tree,raw_e);if (tree.nodeTag(eu)==.identifier) return tree.getNodeSource(eu);
return std.fmt.allocPrint(a, "({s})", .{trimSrc(tree, eu)}); }
fn z223(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_n:Ast.Node.Index) ?Ast.Node.Index {const tree=sem.tree;const un0=unwrapGrouped(tree,raw_n);var b0:[2]Ast.Node.Index=undefined;var b1:[2]Ast.Node.Index=undefined;const bc0=z283(tree,&b0,un0) orelse return null;
if (!std.mem.eql(u8, bc0.name, "@as") or bc0.params.len != 2) return null;
if (!std.mem.eql(u8, sem.canonType(trimSrc(tree, bc0.params[0])), "usize")) return null;
const bc1=z283(tree,&b1,unwrapGrouped(tree,bc0.params[1])) orelse return null;
if (!std.mem.eql(u8, bc1.name, "@bitCast") or bc1.params.len != 1) return null;
const id_n=unwrapGrouped(tree,bc1.params[0]);
if (!isSingleNonVolatileSignedIdentV35(sem, use_node, id_n, "isize")) return null;
return id_n;}fn z172(sem:*const SemanticIndex,raw_n:Ast.Node.Index) bool {const tree=sem.tree;const nf=tree.firstToken(raw_n);const nl=tree.lastToken(raw_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < nf or kl > nl) continue;switch (tree.nodeTag(kn)) {.identifier=>{const inm=tree.getNodeSource(kn);if (sem.resolveIdent(kf,inm)) |ri| {
if (std.mem.indexOf(u8, ri.decl.ty_str, "volatile") != null) return false; }
},.number_literal,.char_literal,.grouped_expression,.unwrap_optional,.array_access,.field_access,.add,.add_wrap,.sub,.sub_wrap,.mul,.mul_wrap,.bit_and,.bit_or,.bit_xor,.shl,.shr,.bit_not=>{},else=>return false,}}return true;}fn z10(tree:*const Ast,blk_n:Ast.Node.Index,buf:*[2]Ast.Node.Index) []const Ast.Node.Index {return switch (tree.nodeTag(blk_n)) {.block,.block_semicolon=>tree.extraDataSlice(tree.nodeData(blk_n).extra_range,Ast.Node.Index),.block_two,.block_two_semicolon=>blk2:{const opt_a,const opt_b=tree.nodeData(blk_n).opt_node_and_opt_node;var n:usize=0;if (opt_a.unwrap()) |a_n|{buf[n]=a_n;n += 1;}if (opt_b.unwrap()) |b_n|{buf[n]=b_n;n += 1;}break :blk2 buf[0..n];},else=>buf[0..0],};}fn z127(sem:*const SemanticIndex,cmp_node:Ast.Node.Index,raw_id:Ast.Node.Index) bool {const tree=sem.tree;const id_u=unwrapGrouped(tree,raw_id);if (!z202(sem,cmp_node,id_u)) return false;const x_name=tree.getNodeSource(id_u);const cmp_tok=tree.firstToken(cmp_node);const f_scope=sem.enclosingFn(cmp_tok) orelse return false;const rx=sem.resolveIdent(cmp_tok,x_name) orelse return false;if (rx.shadowed or rx.is_param or rx.decl.is_global_or_container or !rx.decl.is_const) return false;
if (!std.mem.eql(u8, sem.canonType(rx.decl.ty_str), "i32")) return false;
if (z90(tree,x_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;var stmt_node=cmp_node;var blk_node_opt:?Ast.Node.Index=null;var sp_cur=sem.parents[@intFromEnum(cmp_node)];while (sp_cur!=0) :(sp_cur=sem.parents[sp_cur]) {const sp_n:Ast.Node.Index=@enumFromInt(sp_cur);const sp_tag=tree.nodeTag(sp_n);if (sp_tag==.block or sp_tag==.block_semicolon or sp_tag==.block_two or sp_tag==.block_two_semicolon) {blk_node_opt=sp_n;break;}stmt_node=sp_n;}const blk_n=blk_node_opt orelse return false;var sbuf:[2]Ast.Node.Index=undefined;const stmts=z10(tree,blk_n,&sbuf);const stmt_first=tree.firstToken(stmt_node);for (stmts) |st| {if (@intFromEnum(st)==@intFromEnum(stmt_node) or tree.firstToken(st)>=stmt_first) break;if (tree.firstToken(st)<=rx.decl.decl_last_tok) continue;const fi=tree.fullIf(st) orelse continue;if (fi.ast.else_expr.unwrap()!=null) continue;var then_n=unwrapGrouped(tree,fi.ast.then_expr);var tbuf:[2]Ast.Node.Index=undefined;const t_stmts=z10(tree,then_n,&tbuf);if (t_stmts.len==1) then_n=t_stmts[0];const th_tag=tree.nodeTag(then_n);
if (th_tag != .@"return" and th_tag != .@"break" and th_tag != .@"continue") continue;
const cu=unwrapGrouped(tree,fi.ast.cond_expr);const ctag=tree.nodeTag(cu);if (ctag==.less_than) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(clu)==.identifier and std.mem.eql(u8,tree.getNodeSource(clu),x_name) and isNonNegLitNode(tree,cru) and (parseNonNegIntOrCharLit(trimSrc(tree,cru)) orelse 1)==0) {return true;}} else if (ctag==.greater_than) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(cru)==.identifier and std.mem.eql(u8,tree.getNodeSource(cru),x_name) and isNonNegLitNode(tree,clu) and (parseNonNegIntOrCharLit(trimSrc(tree,clu)) orelse 1)==0) {return true;}}}return false;}fn z58(sem:*const SemanticIndex,raw_node:Ast.Node.Index,want_sty:[]const u8,max_pos:u128,depth:usize,) ?u64 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (z254(sem,u,true)) |ci| {if (!std.mem.eql(u8,ci.ty_str,want_sty) or ci.val > max_pos) return null;return @intCast(ci.val);}const tag=tree.nodeTag(u);if (tag==.bit_or or tag==.bit_and or tag==.bit_xor) {
const lhs,const rhs=tree.nodeData(u).node_and_node;const lv=z58(sem,lhs,want_sty,max_pos,depth + 1) orelse return null;const rv=z58(sem,rhs,want_sty,max_pos,depth + 1) orelse return null;return switch (tag) {.bit_or=>lv | rv,.bit_and=>lv & rv,.bit_xor=>lv ^ rv,else=>unreachable,};}return null;}fn z81(uty:[]const u8) ?struct{sty:[]const u8,max_pos:u128,max_u:u64} {
if (std.mem.eql(u8, uty, "u8")) return .{ .sty = "i8", .max_pos = 0x7F, .max_u = 0xFF };
if (std.mem.eql(u8, uty, "u16")) return .{ .sty = "i16", .max_pos = 0x7FFF, .max_u = 0xFFFF };
if (std.mem.eql(u8, uty, "u32")) return .{ .sty = "i32", .max_pos = 0x7FFF_FFFF, .max_u = 0xFFFF_FFFF };
if (std.mem.eql(u8, uty, "u64")) return .{ .sty = "i64", .max_pos = 0x7FFF_FFFF_FFFF_FFFF, .max_u = 0xFFFF_FFFF_FFFF_FFFF };
return null;}fn z141(tree:*const Ast,raw_br:Ast.Node.Index) bool {const br=unwrapGrouped(tree,raw_br);const tag=tree.nodeTag(br);
if (tag == .@"return" or tag == .@"break" or tag == .@"continue") return true;
switch (tag) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,br) orelse return false;if (stmts.len==0) return false;return z141(tree,stmts[stmts.len - 1]);},else=>return false,}}fn z14(tree:*const Ast,raw_cond:Ast.Node.Index,c_name:[]const u8,has_lo:*bool,lo:*u128,has_hi:*bool,hi:*u128,depth:usize,) void {if (depth > 12) return;const u=unwrapGrouped(tree,raw_cond);const tag=tree.nodeTag(u);if (tag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;z14(tree,l,c_name,has_lo,lo,has_hi,hi,depth + 1);z14(tree,r,c_name,has_lo,lo,has_hi,hi,depth + 1);return;}switch (tag) {.less_than,.less_or_equal,.greater_than,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (tree.nodeTag(lu)==.identifier and std.mem.eql(u8,tree.getNodeSource(lu),c_name) and isNonNegLitNode(tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,ru))) |kv| {switch (tag) {.less_than=>{if (!has_lo.* or kv > lo.*) lo.*=kv;has_lo.*=true;},.less_or_equal=>{if (!has_lo.* or (kv + 1) > lo.*) lo.*=kv + 1;has_lo.*=true;},.greater_than=>{
if (!has_hi.* or kv < hi.*) hi.*=kv;has_hi.*=true;},.greater_or_equal=>{if (kv>=1) {if (!has_hi.* or (kv - 1) < hi.*) hi.*=kv - 1;has_hi.*=true;}},else=>{},}}} else if (tree.nodeTag(ru)==.identifier and std.mem.eql(u8,tree.getNodeSource(ru),c_name) and isNonNegLitNode(tree,lu)) {if (parseNonNegIntOrCharLit(trimSrc(tree,lu))) |kv| {switch (tag) {.greater_than=>{if (!has_lo.* or kv > lo.*) lo.*=kv;has_lo.*=true;},.greater_or_equal=>{if (!has_lo.* or (kv + 1) > lo.*) lo.*=kv + 1;has_lo.*=true;},.less_than=>{if (!has_hi.* or kv < hi.*) hi.*=kv;has_hi.*=true;},.less_or_equal=>{if (kv>=1) {if (!has_hi.* or (kv - 1) < hi.*) hi.*=kv - 1;has_hi.*=true;}},else=>{},}}}},else=>{},}}fn z46(sem:*const SemanticIndex,use_node:Ast.Node.Index,c_name:[]const u8,) ?struct{has_lo:bool,lo:u128,has_hi:bool,hi:u128} {const tree=sem.tree;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return null;const ri=sem.resolveIdent(use_tok,c_name) orelse return null;if (ri.shadowed or ri.decl.is_global_or_container) return null;if (!(ri.is_param or ri.decl.is_const)) return null;
if (!std.mem.eql(u8, sem.canonType(ri.decl.ty_str), "u8")) return null;
if (z90(tree,c_name,f_scope.body_first_tok,f_scope.body_last_tok)) return null;var cur:u32=@intFromEnum(use_node);var blk_node:?Ast.Node.Index=null;var stmt_child:u32=0;while (sem.parents[cur]!=0) {const p=sem.parents[cur];const pn:Ast.Node.Index=@enumFromInt(p);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{blk_node=pn;stmt_child=cur;break;},else=>cur=p,}}const bn=blk_node orelse return null;var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,bn) orelse return null;var target_idx:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==stmt_child) {target_idx=idx;break;}}const tidx=target_idx orelse return null;var has_lo=false;var lo:u128=0;var has_hi=false;var hi:u128=255;for (stmts[0..tidx]) |st| {if (tree.fullIf(st)) |fif| {if (fif.ast.else_expr.unwrap()==null and z141(tree,fif.ast.then_expr)) {z14(tree,fif.ast.cond_expr,c_name,&has_lo,&lo,&has_hi,&hi,0);}}}if (!has_lo and !has_hi) return null;return .{ .has_lo=has_lo,.lo=lo,.has_hi=has_hi,.hi=hi};}fn isEnclosingI16AsTruncateBitCastV38(sem:*const SemanticIndex,trunc_ni:u32) bool {const tree=sem.tree;const out_tr=z247(tree,sem.parents,trunc_ni);
const p_as=sem.parents[out_tr];if (p_as==0) return false;var b_as:[2]Ast.Node.Index=undefined;const bc_as=z283(tree,&b_as,@enumFromInt(p_as)) orelse return false;
if (!std.mem.eql(u8, bc_as.name, "@as") or bc_as.params.len != 2) return false;
if (!std.mem.eql(u8, sem.canonType(trimSrc(tree, bc_as.params[0])), "i16")) return false;
const out_as=z247(tree,sem.parents,p_as);const p_bc=sem.parents[out_as];if (p_bc==0) return false;var b_bc:[2]Ast.Node.Index=undefined;const bc_bc=z283(tree,&b_bc,@enumFromInt(p_bc)) orelse return false;
return std.mem.eql(u8, bc_bc.name, "@bitCast") and bc_bc.params.len == 1; }
fn z137(sem:*const SemanticIndex,bin_ni:u32) bool {const tree=sem.tree;const out_b=z247(tree,sem.parents,bin_ni);const p=sem.parents[out_b];if (p==0) return false;var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,@enumFromInt(p))) |bc| {
if (std.mem.eql(u8, bc.name, "@bitCast") and bc.params.len == 1) {
const out_bc=z247(tree,sem.parents,p);const gp=sem.parents[out_bc];if (gp!=0) {var b_gp:[2]Ast.Node.Index=undefined;if (z283(tree,&b_gp,@enumFromInt(gp))) |bc_gp| {
if (std.mem.eql(u8, bc_gp.name, "@as") and bc_gp.params.len == 2 and std.mem.eql(u8, sem.canonType(trimSrc(tree, bc_gp.params[0])), "u32")) {
const out_as2=z247(tree,sem.parents,gp);const ggp=sem.parents[out_as2];if (ggp!=0 and tree.nodeTag(@enumFromInt(ggp))==.bit_and) return true;}}}}}return false;}fn z221(sem:*const SemanticIndex,raw_x:Ast.Node.Index) ?[]const u8 {const tree=sem.tree;const x=unwrapGrouped(tree,raw_x);const tag=tree.nodeTag(x);if (tag==.bit_and) {const al,const ar=tree.nodeData(x).node_and_node;const alu=unwrapGrouped(tree,al);const aru=unwrapGrouped(tree,ar);const lm72=isNonNegLitNode(tree,alu) or tree.nodeTag(alu)==.sub;const var_u=if (lm72) aru else alu;const mask_u=if (lm72) alu else aru;const lty=exactStaticType(sem,var_u,0) orelse return null;
if (!std.mem.eql(u8, lty, "u64") and !std.mem.eql(u8, lty, "usize") and !std.mem.eql(u8, lty, "u128")) return null;
if (isNonNegLitNode(tree,mask_u)) {const mv=parseNonNegIntOrCharLit(trimSrc(tree,mask_u)) orelse return null;
if (mv <= 0xFF) return "u8";
if (mv <= 0xFFFF) return "u16";
} else if (tree.nodeTag(mask_u)==.sub) {const sl,const sr=tree.nodeData(mask_u).node_and_node;const slu=unwrapGrouped(tree,sl);const sru=unwrapGrouped(tree,sr);if (isNonNegLitNode(tree,sru) and (parseNonNegIntOrCharLit(trimSrc(tree,sru)) orelse 0)==1) {var b_sz:[2]Ast.Node.Index=undefined;if (z283(tree,&b_sz,slu)) |bc_sz| {
if (std.mem.eql(u8, bc_sz.name, "@sizeOf") and bc_sz.params.len == 1) {
if (z234(sem,bc_sz.params[0])) |msz| {
if (msz >= 1 and msz <= 256) return "u8";
if (msz >= 257 and msz <= 65536) return "u16"; } } } } }
} else if (tag==.shr) {const sl,const sr=tree.nodeData(x).node_and_node;const slu=unwrapGrouped(tree,sl);const sru=unwrapGrouped(tree,sr);const lty=exactStaticType(sem,slu,0) orelse return null;if (isNonNegLitNode(tree,sru)) {const sv=parseNonNegIntOrCharLit(trimSrc(tree,sru)) orelse return null;
if (std.mem.eql(u8, lty, "u64")) {
if (sv >= 56 and sv <= 63) return "u8";
if (sv >= 48 and sv <= 55) return "u16";
} else if (std.mem.eql(u8, lty, "u128")) {
if (sv >= 120 and sv <= 127) return "u8";
if (sv >= 112 and sv <= 119) return "u16"; } }
} else if (tag==.identifier) {return z47(sem,x);}return null;}fn z177(tree:*const Ast,raw_br:Ast.Node.Index) bool {const br=unwrapGrouped(tree,raw_br);const btag=tree.nodeTag(br);
if (btag == .@"return") return true;
switch (btag) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{var sb:[2]Ast.Node.Index=undefined;const sts=tree.blockStatements(&sb,br) orelse return false;if (sts.len!=1) return false;
return tree.nodeTag(unwrapGrouped(tree, sts[0])) == .@"return";
},else=>return false,}}fn z17(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,has_hi:*bool,hi:*u128,depth:usize,) void {if (depth > 12) return;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;z17(sem,l,v_name,has_hi,hi,depth + 1);z17(sem,r,v_name,has_hi,hi,depth + 1);return;}switch (ctag) {.greater_than,.greater_or_equal,.less_than,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);var b_side:Ast.Node.Index=undefined;var strict_gt=false;if (tree.nodeTag(lu)==.identifier and std.mem.eql(u8,tree.getNodeSource(lu),v_name) and (ctag==.greater_than or ctag==.greater_or_equal)) {b_side=ru;strict_gt=(ctag==.greater_than);} else if (tree.nodeTag(ru)==.identifier and std.mem.eql(u8,tree.getNodeSource(ru),v_name) and (ctag==.less_than or ctag==.less_or_equal)) {b_side=lu;strict_gt=(ctag==.less_than);} else return;var cand:?u128=null;if (isNonNegLitNode(tree,b_side)) {const kv=parseNonNegIntOrCharLit(trimSrc(tree,b_side)) orelse return;if (strict_gt) {cand=kv;} else if (kv>=1) {cand=kv - 1;}
} else if (z173(sem,b_side)) {const bty=exactStaticType(sem,b_side,0) orelse return;
if (std.mem.eql(u8, bty, "u8")) {
cand=if (strict_gt) 0xFF else 0xFE;
} else if (std.mem.eql(u8, bty, "u16")) {
cand=if (strict_gt) 0xFFFF else 0xFFFE;}}if (cand) |cv| {if (!has_hi.* or cv < hi.*) hi.*=cv;has_hi.*=true;}},else=>{},}}fn z47(sem:*const SemanticIndex,use_node:Ast.Node.Index) ?[]const u8 {const tree=sem.tree;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return null;if (f_scope.is_generic) return null;const v_name=tree.getNodeSource(use_node);const ri=sem.resolveIdent(use_tok,v_name) orelse return null;if (ri.shadowed or ri.decl.is_global_or_container) return null;const lty=sem.canonType(ri.decl.ty_str);
if (!std.mem.eql(u8, lty, "u32") and !std.mem.eql(u8, lty, "u64") and !std.mem.eql(u8, lty, "usize") and !std.mem.eql(u8, lty, "u128")) return null;
if (z90(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return null;if (!(ri.is_param or ri.decl.is_const)) {return z49(sem,use_node,f_scope,ri.decl,v_name) orelse
z48(sem,use_node,f_scope,ri.decl,v_name);}var has_hi=false;var hi:u128=0;var cur:u32=@intFromEnum(use_node);while (sem.parents[cur]!=0 and cur!=f_scope.fn_node) {const p=sem.parents[cur];const pn:Ast.Node.Index=@enumFromInt(p);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{if (tree.firstToken(pn)>=f_scope.body_first_tok and tree.lastToken(pn)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn)) |stmts| {var target_idx:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==cur) {target_idx=idx;break;}}if (target_idx) |tidx| {for (stmts[0..tidx]) |st| {if (!ri.is_param and ri.decl.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif| {if (fif.ast.else_expr.unwrap()==null and z177(tree,fif.ast.then_expr)) {z17(sem,fif.ast.cond_expr,v_name,&has_hi,&hi,0);}}}}}}},else=>{},}cur=p;}if (!has_hi) return null;
if (hi <= 0xFF) return "u8";
if (hi <= 0xFFFF) return "u16";
return null;}fn z16(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,lit_only:bool,has_hi:*bool,hi:*u128,depth:usize,) void {if (depth > 12) return;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;z16(sem,l,v_name,lit_only,has_hi,hi,depth + 1);z16(sem,r,v_name,lit_only,has_hi,hi,depth + 1);return;}switch (ctag) {.less_than,.less_or_equal,.greater_than,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);var b_side:Ast.Node.Index=undefined;var strict_lt=false;if (tree.nodeTag(lu)==.identifier and std.mem.eql(u8,tree.getNodeSource(lu),v_name) and (ctag==.less_than or ctag==.less_or_equal)) {b_side=ru;strict_lt=(ctag==.less_than);} else if (tree.nodeTag(ru)==.identifier and std.mem.eql(u8,tree.getNodeSource(ru),v_name) and (ctag==.greater_than or ctag==.greater_or_equal)) {b_side=lu;strict_lt=(ctag==.greater_than);} else return;if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(b_side),tree.lastToken(b_side),v_name)) return;var cand_exit:?u128=null;if (isNonNegLitNode(tree,b_side)) {
const mv=parseNonNegIntOrCharLit(trimSrc(tree,b_side)) orelse return;cand_exit=if (strict_lt) mv else (std.math.add(u128,mv,1) catch return);} else if (!lit_only and z173(sem,b_side)) {const bty=exactStaticType(sem,b_side,0) orelse return;
if (std.mem.eql(u8, bty, "u8")) {
cand_exit=if (strict_lt) 0xFF else 0x100;
} else if (strict_lt and std.mem.eql(u8, bty, "u16")) {
cand_exit=0xFFFF;}}if (cand_exit) |ce| {if (!has_hi.* or ce < hi.*) hi.*=ce;has_hi.*=true;}},else=>{},}}fn z74(tree:*const Ast,f_scope:FnScopeInfo,v_name:[]const u8,) ?u32 {var mut_count:usize=0;var sole_inc:u32=0;var mi:u32=1;while (mi < tree.nodes.len) :(mi += 1) {const mn:Ast.Node.Index=@enumFromInt(mi);const ftok=tree.firstToken(mn);if (ftok < f_scope.body_first_tok or ftok > f_scope.body_last_tok) continue;const mtag=tree.nodeTag(mn);switch (mtag) {.assign_destructure=>{if (hasAnyIdentRefInTokenRange(tree,ftok,tree.lastToken(mn),v_name)) return null;},.assign,.assign_add,.assign_add_sat,.assign_add_wrap,.assign_bit_and,.assign_bit_or,.assign_bit_xor,.assign_div,.assign_mod,.assign_mul,.assign_mul_sat,.assign_mul_wrap,.assign_shl,.assign_shl_sat,.assign_shr,.assign_sub,.assign_sub_sat,.assign_sub_wrap=>{const ml,const mr=tree.nodeData(mn).node_and_node;const mlu=unwrapGrouped(tree,ml);if (tree.nodeTag(mlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(mlu),v_name)) {mut_count += 1;if (mut_count > 1) return null;if (mtag!=.assign_add and mtag!=.assign_add_wrap) return null;const mru=unwrapGrouped(tree,mr);
if (!isNonNegLitNode(tree,mru) or (parseNonNegIntOrCharLit(trimSrc(tree,mru)) orelse 0)!=1) return null;sole_inc=mi;}},else=>{},}}if (mut_count!=1 or sole_inc==0) return null;return sole_inc;}fn z154(tree:*const Ast,n:Ast.Node.Index,stmt_tok:Ast.TokenIndex) bool {const fsw=tree.fullSwitch(n) orelse return false;if (fsw.label_token==null) return false;const cf=tree.firstToken(fsw.ast.condition);const cl=tree.lastToken(fsw.ast.condition);if (stmt_tok>=cf and stmt_tok<=cl) return false;return true;}fn z18(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,has_hi:*bool,hi:*u128,depth:usize,) void {if (depth > 12) return;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;z18(sem,l,v_name,has_hi,hi,depth + 1);z18(sem,r,v_name,has_hi,hi,depth + 1);return;}switch (ctag) {.greater_than,.greater_or_equal,.less_than,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);var b_side:Ast.Node.Index=undefined;var strict_gt=false;
if (tree.nodeTag(lu)==.identifier and std.mem.eql(u8,tree.getNodeSource(lu),v_name) and (ctag==.greater_than or ctag==.greater_or_equal)) {b_side=ru;strict_gt=(ctag==.greater_than);} else if (tree.nodeTag(ru)==.identifier and std.mem.eql(u8,tree.getNodeSource(ru),v_name) and (ctag==.less_than or ctag==.less_or_equal)) {b_side=lu;strict_gt=(ctag==.less_than);} else return;if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(b_side),tree.lastToken(b_side),v_name)) return;var cand:?u128=null;if (isNonNegLitNode(tree,b_side)) {const kv=parseNonNegIntOrCharLit(trimSrc(tree,b_side)) orelse return;if (strict_gt) {cand=kv;} else if (kv>=1) {cand=kv - 1;}} else if (z173(sem,b_side)) {const bty=exactStaticType(sem,b_side,0) orelse return;
if (std.mem.eql(u8, bty, "u8")) {
cand=if (strict_gt) 0xFF else 0xFE;
} else if (std.mem.eql(u8, bty, "u16")) {
cand=if (strict_gt) 0xFFFF else 0xFFFE;
} else if (std.mem.eql(u8, bty, "u32")) {
cand=if (strict_gt) 0xFFFF_FFFF else 0xFFFF_FFFE;}}if (cand) |cv| {if (!has_hi.* or cv < hi.*) hi.*=cv;has_hi.*=true;}},else=>{},}}fn z236(ty:[]const u8) ?u128 {
if (std.mem.eql(u8, ty, "u8")) return 0xFF;
if (std.mem.eql(u8, ty, "u16")) return 0xFFFF;
if (std.mem.eql(u8, ty, "u32")) return 0xFFFF_FFFF;
return null;}fn z239(sem:*const SemanticIndex,raw_expr:Ast.Node.Index) ?u128 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_expr);var b_min:[2]Ast.Node.Index=undefined;if (z283(tree,&b_min,u)) |bc| {
if (std.mem.eql(u8, bc.name, "@min") and bc.params.len == 2) {
const p0=unwrapGrouped(tree,bc.params[0]);const p1=unwrapGrouped(tree,bc.params[1]);if (z173(sem,p0) and z173(sem,p1)) {const t0=exactStaticType(sem,p0,0) orelse return null;const t1=exactStaticType(sem,p1,0) orelse return null;if (isUnsignedIntAtLeast2(t0) and isUnsignedIntAtLeast2(t1)) {const m0=z236(t0);const m1=z236(t1);if (m0!=null and m1!=null) return @min(m0.?,m1.?);if (m0) |v0| return v0;if (m1) |v1| return v1;}}}}const fi=tree.fullIf(u) orelse return null;if (fi.payload_token!=null or fi.error_token!=null) return null;const else_n=fi.ast.else_expr.unwrap() orelse return null;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);const then_u=unwrapGrouped(tree,fi.ast.then_expr);const else_u=unwrapGrouped(tree,else_n);if (tree.nodeTag(then_u)!=.identifier or tree.nodeTag(else_u)!=.identifier) return null;const ctag=tree.nodeTag(cond_u);if (ctag!=.less_than and ctag!=.less_or_equal and ctag!=.greater_than and ctag!=.greater_or_equal) return null;const cl,const cr=tree.nodeData(cond_u).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(clu)!=.identifier or tree.nodeTag(cru)!=.identifier) return null;const nl=tree.getNodeSource(clu);
const nr=tree.getNodeSource(cru);const nt=tree.getNodeSource(then_u);const ne=tree.getNodeSource(else_u);const is_min=if (ctag==.less_than or ctag==.less_or_equal)
(std.mem.eql(u8,nl,nt) and std.mem.eql(u8,nr,ne))
else
(std.mem.eql(u8,nl,ne) and std.mem.eql(u8,nr,nt));if (!is_min) return null;if (!z173(sem,then_u) or !z173(sem,else_u)) return null;const tt=exactStaticType(sem,then_u,0) orelse return null;const et=exactStaticType(sem,else_u,0) orelse return null;if (!isUnsignedIntAtLeast2(tt) or !isUnsignedIntAtLeast2(et)) return null;const mt=z236(tt);const me=z236(et);if (mt!=null and me!=null) return @min(mt.?,me.?);if (mt) |vt| return vt;if (me) |ve| return ve;return null;}const ForCounterBoundInfoV44=struct {bn_id:u32,didx:usize,fidx:usize,sole_inc:u32,hi_opt:?u128,is_usize_bounded:bool,};fn z85(sem:*const SemanticIndex,f_scope:FnScopeInfo,loop_stmt_in_bn:u32,raw_hi:Ast.Node.Index,) struct{hi_opt:?u128,is_usize_bounded:bool} {const tree=sem.tree;const hi_u=unwrapGrouped(tree,raw_hi);if (isNonNegLitNode(tree,hi_u)) {if (parseNonNegIntOrCharLit(trimSrc(tree,hi_u))) |mv| {return .{ .hi_opt=mv,.is_usize_bounded=(mv<=0xFFFF_FFFF)};}}if (z5(sem,hi_u,0)) |cm| {return .{ .hi_opt=cm,.is_usize_bounded=(cm<=0xFFFF_FFFF)};}if (z239(sem,hi_u)) |mm| {return .{ .hi_opt=mm,.is_usize_bounded=true};}if (z173(sem,hi_u)) {
const bty=exactStaticType(sem,hi_u,0) orelse return .{ .hi_opt=null,.is_usize_bounded=false};if (z236(bty)) |mf| {return .{ .hi_opt=mf,.is_usize_bounded=true};}
if (std.mem.eql(u8, bty, "usize")) {
if (tree.nodeTag(hi_u)==.identifier) {const b_name=tree.getNodeSource(hi_u);if (sem.resolveIdent(tree.firstToken(hi_u),b_name)) |ri_b| {if (!ri_b.shadowed and !ri_b.decl.is_global_or_container and (ri_b.is_param or ri_b.decl.is_const) and
!z90(tree,b_name,f_scope.body_first_tok,f_scope.body_last_tok)) {if (ri_b.decl.is_const and ri_b.decl.init_node!=0) {if (z239(sem,@enumFromInt(ri_b.decl.init_node))) |mm2| {return .{ .hi_opt=mm2,.is_usize_bounded=true};}}var has_hi=false;var hi:u128=0;var cur:u32=loop_stmt_in_bn;while (sem.parents[cur]!=0 and cur!=f_scope.fn_node) {const p=sem.parents[cur];const pn:Ast.Node.Index=@enumFromInt(p);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{if (tree.firstToken(pn)>=f_scope.body_first_tok and tree.lastToken(pn)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn)) |stmts| {var target_idx:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==cur) {target_idx=idx;break;}}if (target_idx) |tidx| {for (stmts[0..tidx]) |st| {if (!ri_b.is_param and ri_b.decl.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif| {if (fif.ast.else_expr.unwrap()==null and z177(tree,fif.ast.then_expr)) {z18(sem,fif.ast.cond_expr,b_name,&has_hi,&hi,0);}}}}}}},else=>{},}cur=p;}if (has_hi) return .{ .hi_opt=hi,.is_usize_bounded=true};}}}return .{ .hi_opt=null,.is_usize_bounded=true};}}
return .{ .hi_opt=null,.is_usize_bounded=false};}fn z1(sem:*const SemanticIndex,f_scope:FnScopeInfo,ri:LocalDeclInfo,v_name:[]const u8,) ?ForCounterBoundInfoV44 {const tree=sem.tree;const decl_n:Ast.Node.Index=@enumFromInt(ri.decl_node);const vd=tree.fullVarDecl(decl_n) orelse return null;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return null;const init_n=vd.ast.init_node.unwrap() orelse return null;const init_u=unwrapGrouped(tree,init_n);if (!isNonNegLitNode(tree,init_u) or (parseNonNegIntOrCharLit(trimSrc(tree,init_u)) orelse 1)!=0) return null;const bn_id=sem.parents[ri.decl_node];if (bn_id==0) return null;const bn:Ast.Node.Index=@enumFromInt(bn_id);switch (tree.nodeTag(bn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{},else=>return null,}if (tree.firstToken(bn) < f_scope.body_first_tok or tree.lastToken(bn) > f_scope.body_last_tok) return null;var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,bn) orelse return null;var didx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==ri.decl_node) {didx_opt=idx;break;}}const didx=didx_opt orelse return null;const sole_inc=z74(tree,f_scope,v_name) orelse return null;
const inc_n:Ast.Node.Index=@enumFromInt(sole_inc);const il_inc,_=tree.nodeData(inc_n).node_and_node;const ilu_inc=unwrapGrouped(tree,il_inc);const ri_inc=sem.resolveIdent(tree.firstToken(ilu_inc),v_name) orelse return null;if (ri_inc.shadowed or ri_inc.decl.decl_node!=ri.decl_node) return null;const inc_tok=tree.firstToken(inc_n);var anc:u32=sole_inc;var found_for:?u32=null;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==bn_id) break;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,inc_tok)) return null;const ptag=tree.nodeTag(pn_par);
if (ptag == .@"defer" or ptag == .@"errdefer" or ptag == .fn_decl) return null;
if (ptag == .@"while" or ptag == .while_simple or ptag == .while_cont) return null;
if (ptag == .@"for" or ptag == .for_simple) {
if (found_for!=null) return null;if (sem.parents[par]==bn_id) {found_for=par;anc=par;break;}const w_id=sem.parents[par];if (w_id==0 or sem.parents[w_id]!=bn_id) return null;const wn:Ast.Node.Index=@enumFromInt(w_id);switch (tree.nodeTag(wn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{},else=>return null,}if (tree.tokenTag(tree.firstToken(wn))!=.l_brace) return null;var wsbuf:[2]Ast.Node.Index=undefined;const wstmts=tree.blockStatements(&wsbuf,wn) orelse return null;if (wstmts.len!=1 or @intFromEnum(wstmts[0])!=par) return null;found_for=par;anc=w_id;break;}anc=par;}const for_id=found_for orelse return null;if (sem.parents[anc]!=bn_id) return null;var fidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {fidx_opt=idx;break;}}const fidx=fidx_opt orelse return null;if (fidx<=didx) return null;const for_node:Ast.Node.Index=@enumFromInt(for_id);const ff=tree.fullFor(for_node) orelse return null;if (ff.inline_token!=null or ff.ast.else_expr!=.none or ff.ast.inputs.len!=1) return null;if (inc_tok < tree.firstToken(ff.ast.then_expr) or inc_tok > tree.lastToken(ff.ast.then_expr)) return null;const inp0=unwrapGrouped(tree,ff.ast.inputs[0]);
if (tree.nodeTag(inp0)!=.for_range) return null;if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(inp0),tree.lastToken(inp0),v_name)) return null;const r_lo,const r_hi_opt=tree.nodeData(inp0).node_and_opt_node;const r_hi=r_hi_opt.unwrap() orelse return null;const lo_u=unwrapGrouped(tree,r_lo);if (!isNonNegLitNode(tree,lo_u) or (parseNonNegIntOrCharLit(trimSrc(tree,lo_u)) orelse 1)!=0) return null;const ub=z85(sem,f_scope,anc,r_hi);return .{.bn_id=bn_id,.didx=didx,.fidx=fidx,.sole_inc=sole_inc,.hi_opt=ub.hi_opt,.is_usize_bounded=ub.is_usize_bounded,};}fn z48(sem:*const SemanticIndex,use_node:Ast.Node.Index,f_scope:FnScopeInfo,ri:LocalDeclInfo,v_name:[]const u8,) ?[]const u8 {const tree=sem.tree;const info=z1(sem,f_scope,ri,v_name) orelse return null;const hi=info.hi_opt orelse return null;const bn:Ast.Node.Index=@enumFromInt(info.bn_id);var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,bn) orelse return null;var use_child:u32=@intFromEnum(use_node);while (sem.parents[use_child]!=0 and sem.parents[use_child]!=info.bn_id) {use_child=sem.parents[use_child];}if (sem.parents[use_child]!=info.bn_id) return null;var tidx_opt:?usize=null;
for (stmts,0..) |st,idx| {if (@intFromEnum(st)==use_child) {tidx_opt=idx;break;}}const tidx=tidx_opt orelse return null;if (tidx<=info.fidx) return null;
if (hi <= 0xFF) return "u8";
if (hi <= 0xFFFF) return "u16";
return null;}fn z196(tree:*const Ast,p_ni:u32,child_ni:u32,allow_while_cont:bool) bool {if (p_ni==0) return false;const pn:Ast.Node.Index=@enumFromInt(p_ni);switch (tree.nodeTag(pn)) {
.block, .block_semicolon, .block_two, .block_two_semicolon => return true, .@"if", .if_simple => {
const fif=tree.fullIf(pn) orelse return false;if (fif.payload_token!=null or fif.error_token!=null) return false;if (@intFromEnum(unwrapGrouped(tree,fif.ast.then_expr))==child_ni) return true;if (fif.ast.else_expr.unwrap()) |ee| {if (@intFromEnum(unwrapGrouped(tree,ee))==child_ni) return true;}return false;
}, .@"for", .for_simple => {
const ff=tree.fullFor(pn) orelse return false;return @intFromEnum(unwrapGrouped(tree,ff.ast.then_expr))==child_ni;
}, .@"while", .while_simple, .while_cont => {
const wh=tree.fullWhile(pn) orelse return false;if (@intFromEnum(unwrapGrouped(tree,wh.ast.then_expr))==child_ni) return true;if (allow_while_cont) {if (wh.ast.cont_expr.unwrap()) |ce| {if (@intFromEnum(unwrapGrouped(tree,ce))==child_ni) return true;}}return false;},else=>return false,}}fn z183(sem:*const SemanticIndex,inc_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(inc_node);if (tree.nodeTag(inc_node)!=.assign_add_wrap) return false;if (!z196(tree,sem.parents[ni],ni,false)) return false;const f_scope=sem.enclosingFn(tree.firstToken(inc_node)) orelse return false;if (f_scope.is_generic) return false;const il,const ir=tree.nodeData(inc_node).node_and_node;const ilu=unwrapGrouped(tree,il);const iru=unwrapGrouped(tree,ir);if (tree.nodeTag(ilu)!=.identifier) return false;if (!isNonNegLitNode(tree,iru) or (parseNonNegIntOrCharLit(trimSrc(tree,iru)) orelse 0)!=1) return false;const v_name=tree.getNodeSource(ilu);const ri=sem.resolveIdent(tree.firstToken(ilu),v_name) orelse return false;if (ri.shadowed or ri.is_param or ri.decl.is_const or ri.decl.is_global_or_container) return false;
if (z90(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;const lty=sem.canonType(ri.decl.ty_str);const info=z1(sem,f_scope,ri.decl,v_name) orelse return false;if (info.sole_inc!=ni) return false;
if (std.mem.eql(u8, lty, "u8")) return (info.hi_opt != null and info.hi_opt.? <= 0xFF);
if (std.mem.eql(u8, lty, "u16")) return (info.hi_opt != null and info.hi_opt.? <= 0xFFFF);
if (std.mem.eql(u8, lty, "u32")) return (info.hi_opt != null and info.hi_opt.? <= 0xFFFF_FFFF);
if (std.mem.eql(u8, lty, "usize")) {
if (info.hi_opt) |hv| return hv<=0xFFFF_FFFF;return info.is_usize_bounded;}
if (std.mem.eql(u8, lty, "u64")) {
if (info.hi_opt) |hv| return hv<=0xFFFF_FFFF_FFFF_FFFF;return info.is_usize_bounded;}
if (std.mem.eql(u8, lty, "u128")) {
if (info.hi_opt!=null) return true;return info.is_usize_bounded;}return false;}fn z163(tree:*const Ast,parents:[]const u32,addr_ni:u32,var_name:[]const u8) ?u32 {const addr_n:Ast.Node.Index=@enumFromInt(addr_ni);if (tree.nodeTag(addr_n)!=.address_of) return null;const sub=unwrapGrouped(tree,tree.nodeData(addr_n).node);if (tree.nodeTag(sub)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(sub),var_name)) return null;const vd_ni=parents[addr_ni];if (vd_ni==0) return null;const vd_n:Ast.Node.Index=@enumFromInt(vd_ni);const vd=tree.fullVarDecl(vd_n) orelse return null;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_const or vd.ast.type_node!=.none) return null;const vd_in=vd.ast.init_node.unwrap() orelse return null;if (@intFromEnum(unwrapGrouped(tree,vd_in))!=addr_ni) return null;const ref_nm=tree.tokenSlice(vd.ast.mut_token + 1);
if (!std.mem.eql(u8,ref_nm,"ref")) return null;
const blk_ni=parents[vd_ni];if (blk_ni==0) return null;const blk_n:Ast.Node.Index=@enumFromInt(blk_ni);if (!z122(tree,blk_n)) return null;var sb:[2]Ast.Node.Index=undefined;const sts=tree.blockStatements(&sb,blk_n) orelse return null;if (sts.len!=4 or @intFromEnum(sts[0])!=vd_ni) return null;const vd_tmp=tree.fullVarDecl(sts[1]) orelse return null;if (tree.tokenTag(vd_tmp.ast.mut_token)!=.keyword_const) return null;const tmp_nm=tree.tokenSlice(vd_tmp.ast.mut_token + 1);
if (!std.mem.eql(u8,tmp_nm,"tmp")) return null;
const tmp_in=unwrapGrouped(tree,vd_tmp.ast.init_node.unwrap() orelse return null);if (tree.nodeTag(tmp_in)!=.deref) return null;const tmp_base=unwrapGrouped(tree,tree.nodeData(tmp_in).node);
if (tree.nodeTag(tmp_base)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(tmp_base),"ref")) return null;
const st2=unwrapGrouped(tree,sts[2]);switch (tree.nodeTag(st2)) {.assign_add,.assign_add_wrap,.assign_sub,.assign_sub_wrap=>{const al,const ar=tree.nodeData(st2).node_and_node;const alu=unwrapGrouped(tree,al);if (tree.nodeTag(alu)!=.deref) return null;const ab=unwrapGrouped(tree,tree.nodeData(alu).node);
if (tree.nodeTag(ab)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(ab),"ref")) return null;
if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(ar),tree.lastToken(ar),"ref")) return null;
},else=>return null,}const st3=unwrapGrouped(tree,sts[3]);
if (tree.nodeTag(st3)!=.@"break") return null;
_,const br_val_opt=tree.nodeData(st3).opt_token_and_opt_node;const br_val=unwrapGrouped(tree,br_val_opt.unwrap() orelse return null);
if (tree.nodeTag(br_val)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(br_val),"tmp")) return null;
var ref_tok_cnt:usize=0;var ti:u32=tree.firstToken(blk_n);const tl:u32=tree.lastToken(blk_n);while (ti<=tl) : (ti+=1) {
if (tree.tokenTag(ti)==.identifier and std.mem.eql(u8,tree.tokenSlice(ti),"ref")) ref_tok_cnt+=1;
}if (ref_tok_cnt!=3) return null;return blk_ni;}fn z95(sem:*const SemanticIndex,var_name:[]const u8,start_tok:Ast.TokenIndex,end_tok:Ast.TokenIndex) bool {const tree=sem.tree;if (start_tok > end_tok) return false;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < start_tok or kl > end_tok) continue;if (tree.nodeTag(kn)==.address_of) {const sub=unwrapGrouped(tree,tree.nodeData(kn).node);if (z62(tree,sub)) |bname| {if (std.mem.eql(u8,bname,var_name)) {if (z163(tree,sem.parents,@intCast(idx),var_name)==null) return true;}}}}return false;}fn countVarMutationsInSpanV44(tree:*const Ast,start_tok:Ast.TokenIndex,end_tok:Ast.TokenIndex,v_name:[]const u8,) usize {if (start_tok > end_tok) return 0;var cnt:usize=0;var mi:u32=1;while (mi < tree.nodes.len) :(mi += 1) {const mn:Ast.Node.Index=@enumFromInt(mi);const ftok=tree.firstToken(mn);const ltok=tree.lastToken(mn);const mtag=tree.nodeTag(mn);if (mtag==.address_of) {const sub_a=unwrapGrouped(tree,tree.nodeData(mn).node);if (z62(tree,sub_a)) |bn_a| {if (std.mem.eql(u8,bn_a,v_name)) {const pad_s=if (ftok>=4) ftok - 4 else 0;const pad_e=ltok + 24;
if (!(pad_e < start_tok or pad_s > end_tok)) {cnt += 1;if (cnt > 1) return cnt;}}}}if (ftok < start_tok or ltok > end_tok) continue;switch (mtag) {.assign_destructure=>{if (hasAnyIdentRefInTokenRange(tree,ftok,ltok,v_name)) return 99;},.assign,.assign_add,.assign_add_sat,.assign_add_wrap,.assign_bit_and,.assign_bit_or,.assign_bit_xor,.assign_div,.assign_mod,.assign_mul,.assign_mul_sat,.assign_mul_wrap,.assign_shl,.assign_shl_sat,.assign_shr,.assign_sub,.assign_sub_sat,.assign_sub_wrap=>{const ml,_=tree.nodeData(mn).node_and_node;const mlu=unwrapGrouped(tree,ml);if (tree.nodeTag(mlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(mlu),v_name)) {cnt += 1;if (cnt > 1) return cnt;}},else=>{},}}return cnt;}fn z199(sem:*const SemanticIndex,raw_r:Ast.Node.Index) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_r);const rty=exactStaticType(sem,u,0) orelse return false;if (!isUnsignedIntAtLeast2(rty)) return false;if (z173(sem,u)) return true;const tag=tree.nodeTag(u);if (tag==.add or tag==.add_wrap) {const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const l_ok=isNonNegLitNode(tree,lu) or z173(sem,lu);
const r_ok=isNonNegLitNode(tree,ru) or z173(sem,ru);return l_ok and r_ok;}return false;}fn z231(sem:*const SemanticIndex,n:Ast.Node.Index,v_name:[]const u8,decl_node:u32) bool {const tree=sem.tree;if (tree.nodeTag(n)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(n),v_name)) return false;const ri=sem.resolveIdent(tree.firstToken(n),v_name) orelse return false;return !ri.shadowed and ri.decl.decl_node==decl_node;}fn z100(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_node:u32,depth:usize,) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;return z100(sem,l,v_name,decl_node,depth + 1) or
z100(sem,r,v_name,decl_node,depth + 1);}switch (ctag) {.bang_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (z231(sem,lu,v_name,decl_node) and isNonNegLitNode(tree,ru)) {return (parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse 1)==0;}if (z231(sem,ru,v_name,decl_node) and isNonNegLitNode(tree,lu)) {return (parseNonNegIntOrCharLit(trimSrc(tree,lu)) orelse 1)==0;}return false;},.greater_than,.less_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_than) lu else ru;const r_side=if (ctag==.greater_than) ru else lu;if (!z231(sem,v_side,v_name,decl_node)) return false;if (isNonNegLitNode(tree,r_side)) {return parseNonNegIntOrCharLit(trimSrc(tree,r_side))!=null;}if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(r_side),tree.lastToken(r_side),v_name)) return false;return z199(sem,r_side);},.greater_or_equal,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_or_equal) lu else ru;
const k_side=if (ctag==.greater_or_equal) ru else lu;if (!z231(sem,v_side,v_name,decl_node)) return false;if (!isNonNegLitNode(tree,k_side)) return false;return (parseNonNegIntOrCharLit(trimSrc(tree,k_side)) orelse 0)>=1;},else=>return false,}}fn z190(sem:*const SemanticIndex,dec_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(dec_node);if (tree.nodeTag(dec_node)!=.assign_sub_wrap) return false;if (!z196(tree,sem.parents[ni],ni,true)) return false;const dec_tok=tree.firstToken(dec_node);const f_scope=sem.enclosingFn(dec_tok) orelse return false;if (f_scope.is_generic) return false;const dl,const dr=tree.nodeData(dec_node).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (tree.nodeTag(dlu)!=.identifier) return false;if (!isNonNegLitNode(tree,dru) or (parseNonNegIntOrCharLit(trimSrc(tree,dru)) orelse 0)!=1) return false;const v_name=tree.getNodeSource(dlu);const ri=sem.resolveIdent(tree.firstToken(dlu),v_name) orelse return false;if (ri.shadowed or ri.is_param or ri.decl.is_const or ri.decl.is_global_or_container) return false;const vd=tree.fullVarDecl(@enumFromInt(ri.decl.decl_node)) orelse return false;
if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return false;const vty=if (ri.decl.ty_str.len > 0)
sem.canonType(ri.decl.ty_str)
else if (ri.decl.init_node!=0)
(exactStaticType(sem,@enumFromInt(ri.decl.init_node),0) orelse return false)
else
return false;if (!isUnsignedIntAtLeast2(vty)) return false;if (z90(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;var anc:u32=ni;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) return false;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,dec_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag == .@"defer" or ptag == .@"errdefer" or ptag == .fn_decl) return false;
if (ptag == .@"for" or ptag == .for_simple) return false;
if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token!=null or wh.payload_token!=null or wh.error_token!=null or wh.ast.else_expr!=.none) return false;if (dec_tok>=tree.firstToken(wh.ast.cond_expr) and dec_tok<=tree.lastToken(wh.ast.cond_expr)) return false;const in_then=dec_tok>=tree.firstToken(wh.ast.then_expr) and dec_tok<=tree.lastToken(wh.ast.then_expr);const in_cont=if (wh.ast.cont_expr.unwrap()) |ce| (dec_tok>=tree.firstToken(ce) and dec_tok<=tree.lastToken(ce)) else false;if (!in_then and !in_cont) return false;if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),v_name)!=1) return false;return z100(sem,wh.ast.cond_expr,v_name,ri.decl.decl_node,0);}if (tree.fullIf(pn_par)) |fif| {if (dec_tok>=tree.firstToken(fif.ast.cond_expr) and dec_tok<=tree.lastToken(fif.ast.cond_expr)) return false;if (fif.payload_token==null and fif.error_token==null) {if (dec_tok>=tree.firstToken(fif.ast.then_expr) and dec_tok<=tree.lastToken(fif.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),v_name)==1 and
z100(sem,fif.ast.cond_expr,v_name,ri.decl.decl_node,0)) {return true;}}}}anc=par;}return false;}fn portableUnsignedRankV45(ty:[]const u8) ?u8 {
if (std.mem.eql(u8, ty, "u8")) return 1;
if (std.mem.eql(u8, ty, "u16")) return 2;
if (std.mem.eql(u8, ty, "u32")) return 3;
if (std.mem.eql(u8, ty, "usize")) return 4;
if (std.mem.eql(u8, ty, "u64")) return 5;
if (std.mem.eql(u8, ty, "u128")) return 6;
return null;}fn z237(ty:[]const u8) ?u128 {
if (std.mem.eql(u8, ty, "u8")) return 0xFF;
if (std.mem.eql(u8, ty, "u16")) return 0xFFFF;
if (std.mem.eql(u8, ty, "u32") or std.mem.eql(u8, ty, "usize")) return 0xFFFF_FFFF;
if (std.mem.eql(u8, ty, "u64")) return 0xFFFF_FFFF_FFFF_FFFF;
if (std.mem.eql(u8, ty, "u128")) return std.math.maxInt(u128);
return null;}fn z101(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_node:u32,vty:[]const u8,depth:usize,) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;return z101(sem,l,v_name,decl_node,vty,depth + 1) or
z101(sem,r,v_name,decl_node,vty,depth + 1);}const max_p=z237(vty) orelse return false;const v_rank=portableUnsignedRankV45(vty) orelse return false;switch (ctag) {.less_than,.greater_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_than) lu else ru;const r_side=if (ctag==.less_than) ru else lu;if (!z231(sem,v_side,v_name,decl_node)) return false;if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(r_side),tree.lastToken(r_side),v_name)) return false;if (isNonNegLitNode(tree,r_side)) {const mv=parseNonNegIntOrCharLit(trimSrc(tree,r_side)) orelse return false;return mv<=max_p;}if (z173(sem,r_side)) {const rty=exactStaticType(sem,r_side,0) orelse return false;const r_rank=portableUnsignedRankV45(rty) orelse return false;return r_rank<=v_rank;}return false;},.less_or_equal,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_or_equal) lu else ru;const r_side=if (ctag==.less_or_equal) ru else lu;if (!z231(sem,v_side,v_name,decl_node)) return false;
if (!isNonNegLitNode(tree,r_side)) return false;const mv=parseNonNegIntOrCharLit(trimSrc(tree,r_side)) orelse return false;return mv < max_p;},else=>return false,}}fn z197(sem:*const SemanticIndex,inc_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(inc_node);if (tree.nodeTag(inc_node)!=.assign_add_wrap) return false;if (!z196(tree,sem.parents[ni],ni,false)) return false;const inc_tok=tree.firstToken(inc_node);const inc_last_tok=tree.lastToken(inc_node);const f_scope=sem.enclosingFn(inc_tok) orelse return false;if (f_scope.is_generic) return false;const il,const ir=tree.nodeData(inc_node).node_and_node;const ilu=unwrapGrouped(tree,il);const iru=unwrapGrouped(tree,ir);if (tree.nodeTag(ilu)!=.identifier) return false;if (!isNonNegLitNode(tree,iru) or (parseNonNegIntOrCharLit(trimSrc(tree,iru)) orelse 0)!=1) return false;const v_name=tree.getNodeSource(ilu);const ri=sem.resolveIdent(tree.firstToken(ilu),v_name) orelse return false;if (ri.shadowed or ri.is_param or ri.decl.is_const or ri.decl.is_global_or_container) return false;const vd=tree.fullVarDecl(@enumFromInt(ri.decl.decl_node)) orelse return false;
if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return false;const vty=if (ri.decl.ty_str.len > 0)
sem.canonType(ri.decl.ty_str)
else if (ri.decl.init_node!=0)
(exactStaticType(sem,@enumFromInt(ri.decl.init_node),0) orelse return false)
else
return false;if (portableUnsignedRankV45(vty)==null) return false;if (z90(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;var anc:u32=ni;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) return false;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,inc_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag == .@"defer" or ptag == .@"errdefer" or ptag == .fn_decl) return false;
if (ptag == .@"for" or ptag == .for_simple) return false;
if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token!=null or wh.payload_token!=null or wh.error_token!=null or wh.ast.else_expr!=.none) return false;if (inc_tok < tree.firstToken(wh.ast.then_expr) or inc_tok > tree.lastToken(wh.ast.then_expr)) return false;if (inc_last_tok < tree.lastToken(wh.ast.then_expr) and
hasAnyIdentRefInTokenRange(tree,inc_last_tok + 1,tree.lastToken(wh.ast.then_expr),v_name)) {return false;}if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),v_name)!=1) return false;return z101(sem,wh.ast.cond_expr,v_name,ri.decl.decl_node,vty,0);}if (tree.fullIf(pn_par)) |fif| {if (inc_tok>=tree.firstToken(fif.ast.cond_expr) and inc_tok<=tree.lastToken(fif.ast.cond_expr)) return false;if (fif.payload_token==null and fif.error_token==null) {if (inc_tok>=tree.firstToken(fif.ast.then_expr) and inc_tok<=tree.lastToken(fif.ast.then_expr)) {if (!(inc_last_tok < tree.lastToken(fif.ast.then_expr) and
hasAnyIdentRefInTokenRange(tree,inc_last_tok + 1,tree.lastToken(fif.ast.then_expr),v_name))) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),v_name)==1 and
z101(sem,fif.ast.cond_expr,v_name,ri.decl.decl_node,vty,0)) {return true;}}}}}anc=par;}return false;}fn z122(tree:*const Ast,n:Ast.Node.Index) bool {return switch (tree.nodeTag(n)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>true,else=>false,};}fn z232(sem:*const SemanticIndex,n:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32) bool {const tree=sem.tree;if (tree.nodeTag(n)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(n),v_name)) return false;const ri=sem.resolveIdent(tree.firstToken(n),v_name) orelse return false;return !ri.shadowed and ri.decl.decl_first_tok==decl_first_tok;}fn z222(sem:*const SemanticIndex,raw_s:Ast.Node.Index,a_name:[]const u8,a_decl:u32) ?u128 {const tree=sem.tree;const su=unwrapGrouped(tree,raw_s);const stg=tree.nodeTag(su);if (stg!=.sub and !(stg==.sub_wrap and z188(sem,su))) return null;const sl,const sr=tree.nodeData(su).node_and_node;const slu=unwrapGrouped(tree,sl);if (!z232(sem,slu,a_name,a_decl)) return null;const a_uty=exactStaticType(sem,slu,0) orelse return null;const kv=z51(sem,sr,a_uty) orelse return null;const max_p=z237(a_uty) orelse return null;return if (kv<=max_p) kv else null;}
fn z37(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,lo_name:[]const u8,lo_decl:u32,hi_name:[]const u8,hi_decl:u32,depth:usize) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;return z37(sem,l,lo_name,lo_decl,hi_name,hi_decl,depth + 1) or
z37(sem,r,lo_name,lo_decl,hi_name,hi_decl,depth + 1);}switch (ctag) {.less_than=>{const l,const r=tree.nodeData(u).node_and_node;return z232(sem,unwrapGrouped(tree,l),lo_name,lo_decl) and z232(sem,unwrapGrouped(tree,r),hi_name,hi_decl);},.greater_than=>{const l,const r=tree.nodeData(u).node_and_node;return z232(sem,unwrapGrouped(tree,l),hi_name,hi_decl) and z232(sem,unwrapGrouped(tree,r),lo_name,lo_decl);},else=>return false,}}fn z27(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,a_name:[]const u8,a_decl:u32,b_name:[]const u8,b_decl:u32,depth:usize,) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;return z27(sem,l,a_name,a_decl,b_name,b_decl,depth + 1) or
z27(sem,r,a_name,a_decl,b_name,b_decl,depth + 1);}switch (ctag) {.greater_than,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (z232(sem,lu,a_name,a_decl) and z232(sem,ru,b_name,b_decl)) return true;return z232(sem,ru,b_name,b_decl) and z222(sem,lu,a_name,a_decl)!=null;},.less_than,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (z232(sem,lu,b_name,b_decl) and z232(sem,ru,a_name,a_decl)) return true;return z232(sem,lu,b_name,b_decl) and z222(sem,ru,a_name,a_decl)!=null;},else=>return false,}}fn z35(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,a_name:[]const u8,a_decl:u32,b_name:[]const u8,b_decl:u32,depth:usize,) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;return z35(sem,l,a_name,a_decl,b_name,b_decl,depth + 1) or
z35(sem,r,a_name,a_decl,b_name,b_decl,depth + 1);}switch (ctag) {.less_than,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (z232(sem,lu,a_name,a_decl) and z232(sem,ru,b_name,b_decl)) return true;return z232(sem,ru,b_name,b_decl) and z222(sem,lu,a_name,a_decl)!=null;},.greater_than,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (z232(sem,lu,b_name,b_decl) and z232(sem,ru,a_name,a_decl)) return true;return z232(sem,lu,b_name,b_decl) and z222(sem,ru,a_name,a_decl)!=null;},else=>return false,}}const ResolvedLocalUnsignedV46=struct {name:[]const u8,decl_node:u32,decl_first_tok:u32,decl_last_tok:u32,is_param:bool,is_const:bool,is_for_range_cap:bool,init_node:u32,uty:[]const u8,};fn z256(sem:*const SemanticIndex,f_scope:FnScopeInfo,n:Ast.Node.Index,) ?ResolvedLocalUnsignedV46 {const tree=sem.tree;if (tree.nodeTag(n)!=.identifier) return null;const nm=tree.getNodeSource(n);const ri=sem.resolveIdent(tree.firstToken(n),nm) orelse return null;
if (ri.shadowed or ri.decl.is_global_or_container or ri.decl.is_for_elem_capture) return null;const uty=if (ri.decl.ty_str.len > 0)
sem.canonType(ri.decl.ty_str)
else if (!ri.is_param and ri.decl.init_node!=0 and std.mem.indexOf(u8,ri.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri.decl.init_str,"@max")==null)
(exactStaticType(sem,@enumFromInt(ri.decl.init_node),0) orelse return null)
else
return null;if (portableUnsignedRankV45(uty)==null) return null;if (z95(sem,nm,f_scope.body_first_tok,f_scope.body_last_tok)) return null;const is_for_cap=!ri.is_param and ri.decl.is_const and ri.decl.decl_node!=0 and ri.decl.decl_node < tree.nodes.len and
(tree.nodeTag(@enumFromInt(ri.decl.decl_node))==.@"for" or tree.nodeTag(@enumFromInt(ri.decl.decl_node))==.for_simple);
return .{.name=nm,.decl_node=ri.decl.decl_node,.decl_first_tok=ri.decl.decl_first_tok,.decl_last_tok=ri.decl.decl_last_tok,.is_param=ri.is_param,.is_const=ri.decl.is_const,.is_for_range_cap=is_for_cap,.init_node=ri.decl.init_node,.uty=uty,};}fn z28(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,k_need:u128,depth:usize,) bool {if (depth > 12 or k_need==0) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;return z28(sem,l,v_name,decl_first_tok,k_need,depth + 1) or
z28(sem,r,v_name,decl_first_tok,k_need,depth + 1);}switch (ctag) {.bang_equal=>{if (k_need!=1) return false;const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (z232(sem,lu,v_name,decl_first_tok) and isNonNegLitNode(tree,ru)) {return (parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse 1)==0;}if (z232(sem,ru,v_name,decl_first_tok) and isNonNegLitNode(tree,lu)) {return (parseNonNegIntOrCharLit(trimSrc(tree,lu)) orelse 1)==0;}return false;},.greater_or_equal,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_or_equal) lu else ru;const c_side=if (ctag==.greater_or_equal) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;const cv=z51(sem,c_side,exactStaticType(sem,v_side,0)) orelse return false;return cv>=k_need;},.greater_than,.less_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_than) lu else ru;const c_side=if (ctag==.greater_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;
if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(c_side),tree.lastToken(c_side),v_name)) return false;if (z51(sem,c_side,exactStaticType(sem,v_side,0))) |cv| {const min_v=std.math.add(u128,cv,1) catch return true;return min_v>=k_need;}if (k_need==1 and z173(sem,c_side)) {const cty=exactStaticType(sem,c_side,0) orelse return false;return portableUnsignedRankV45(cty)!=null;}return false;},else=>return false,}}fn z36(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,k_need:u128,depth:usize,) bool {if (depth > 12 or k_need==0) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;return z36(sem,l,v_name,decl_first_tok,k_need,depth + 1) or
z36(sem,r,v_name,decl_first_tok,k_need,depth + 1);}switch (ctag) {.equal_equal=>{if (k_need!=1) return false;const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (z232(sem,lu,v_name,decl_first_tok)) {return (z51(sem,ru,exactStaticType(sem,lu,0)) orelse 1)==0;}if (z232(sem,ru,v_name,decl_first_tok)) {return (z51(sem,lu,exactStaticType(sem,ru,0)) orelse 1)==0;}return false;},.less_than,.greater_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_than) lu else ru;const c_side=if (ctag==.less_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;const cv=z51(sem,c_side,exactStaticType(sem,v_side,0)) orelse return false;return cv>=k_need;},.less_or_equal,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_or_equal) lu else ru;const c_side=if (ctag==.less_or_equal) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;const cv=z51(sem,c_side,exactStaticType(sem,v_side,0)) orelse return false;
const min_v=std.math.add(u128,cv,1) catch return true;return min_v>=k_need;},else=>return false,}}fn z195(sem:*const SemanticIndex,f_scope:FnScopeInfo,sub_node:Ast.Node.Index,lu:Ast.Node.Index,ru:Ast.Node.Index) bool {const tree=sem.tree;if (tree.nodeTag(lu)!=.identifier) return false;const va=z256(sem,f_scope,lu) orelse return false;const sty=exactStaticType(sem,sub_node,0) orelse return false;const rty=exactStaticType(sem,ru,0) orelse return false;if (!std.mem.eql(u8,sty,va.uty) or !std.mem.eql(u8,rty,va.uty)) return false;if (!z171(sem,ru)) return false;var shr_cand=ru;if (tree.nodeTag(ru)==.bit_and) {const bl,const br=tree.nodeData(ru).node_and_node;const blu=unwrapGrouped(tree,bl);const bru=unwrapGrouped(tree,br);if (tree.nodeTag(blu)==.shr) shr_cand=blu else if (tree.nodeTag(bru)==.shr) shr_cand=bru else return false;}if (tree.nodeTag(shr_cand)!=.shr) return false;const sh_l,const sh_r=tree.nodeData(shr_cand).node_and_node;if (!z232(sem,unwrapGrouped(tree,sh_l),va.name,va.decl_first_tok)) return false;return z53(sem,sh_r,0)!=null;}fn z147(tree:*const Ast,parents:[]const u32,start_ni:u32) bool {var prev:u32=start_ni;var cur=parents[start_ni];var guard:usize=0;
while (cur!=0 and guard < 64) :(guard += 1) {const pn:Ast.Node.Index=@enumFromInt(cur);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon,.fn_decl=>return false,
.array_access=>{_,const idx_n=tree.nodeData(pn).node_and_node;if (prev==@intFromEnum(idx_n)) return false;},
.shr=>{_,const sr_n=tree.nodeData(pn).node_and_node;if (prev==@intFromEnum(sr_n)) return true;},
.shl,.shl_sat,.builtin_call,.builtin_call_two,.builtin_call_comma,.builtin_call_two_comma=>return true,
else=>{},}prev=cur;cur=parents[cur];}return false;}fn z133(tree:*const Ast,parents:[]const u32,start_ni:u32) bool {var cur=start_ni;var g:usize=0;while (cur!=0 and g < 24) : (g += 1) {const p=parents[cur];if (p==0) return false;const pn:Ast.Node.Index=@enumFromInt(p);if (z122(tree,pn) and tree.tokenTag(tree.firstToken(pn))==.l_brace) return false;if (tree.fullIf(pn)) |fif| {if (@intFromEnum(fif.ast.then_expr)==cur) return true;if (fif.ast.else_expr.unwrap()) |ee| { if (@intFromEnum(ee)==cur) return true;}return false;}cur=p;}return false;}fn z191(sem:*const SemanticIndex,f_scope:FnScopeInfo,sub_node:Ast.Node.Index,lu:Ast.Node.Index,ru:Ast.Node.Index) bool {const tree=sem.tree;const sub_tok=tree.firstToken(sub_node);const sub_last_tok=tree.lastToken(sub_node);
// Case A: `(va - 1) -% vb` under `vb < va` (e.g. `(sv.count - 1) -% i` or `(len - 1) -% xs`)
if ((tree.nodeTag(lu)==.sub or (tree.nodeTag(lu)==.sub_wrap and z188(sem,lu)))) {const al,const ar=tree.nodeData(lu).node_and_node;const alu=unwrapGrouped(tree,al);const aru=unwrapGrouped(tree,ar);if (isNonNegLitNode(tree,aru) and (parseNonNegIntOrCharLit(trimSrc(tree,aru)) orelse 0)==1) {if (tree.nodeTag(ru)==.identifier) {if (z256(sem,f_scope,ru)) |vb| {if (tree.nodeTag(alu)==.identifier) {if (z256(sem,f_scope,alu)) |va| {if (va.decl_first_tok!=vb.decl_first_tok and std.mem.eql(u8,va.uty,vb.uty)) {var anc:u32=@intFromEnum(sub_node);var crossed=false;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn,sub_tok)) break;const ptg=tree.nodeTag(pn);
if (ptg==.@"defer" or ptg==.@"errdefer" or ptg==.fn_decl) break;
if (!crossed and ptg==.bool_and) {const ol,const or_r=tree.nodeData(pn).node_and_node;if (sub_tok>=tree.firstToken(or_r) and sub_last_tok<=tree.lastToken(or_r) and
countVarMutationsInSpanV44(tree,tree.firstToken(pn),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(pn),sub_last_tok,vb.name)==0 and
z37(sem,ol,vb.name,vb.decl_first_tok,va.name,va.decl_first_tok,0)) return true;}if (!crossed) {if (tree.fullWhile(pn)) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none and
sub_tok>=tree.firstToken(wh.ast.then_expr) and sub_last_tok<=tree.lastToken(wh.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),sub_last_tok,vb.name)==0 and
z37(sem,wh.ast.cond_expr,vb.name,vb.decl_first_tok,va.name,va.decl_first_tok,0)) return true;}if (tree.fullIf(pn)) |fif| {if (fif.payload_token==null and fif.error_token==null and z122(tree,fif.ast.then_expr) and
sub_tok>=tree.firstToken(fif.ast.then_expr) and sub_last_tok<=tree.lastToken(fif.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),sub_last_tok,vb.name)==0 and
z37(sem,fif.ast.cond_expr,vb.name,vb.decl_first_tok,va.name,va.decl_first_tok,0)) return true;}}if (z122(tree,pn) and tree.firstToken(pn)>=f_scope.body_first_tok and tree.lastToken(pn)<=f_scope.body_last_tok) {var sb:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sb,pn)) |sts| {var ti_o:?usize=null;for (sts,0..) |st,si| { if (@intFromEnum(st)==anc) { ti_o=si;break;}}if (ti_o) |ti| {const end_t=tree.lastToken(sts[ti]);for (sts[0..ti]) |st| {if (!va.is_param and va.decl_last_tok>=tree.firstToken(st)) continue;if (!vb.is_param and vb.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fd| {if (fd.ast.else_expr.unwrap()==null and z213(tree,fd.ast.then_expr) and
z35(sem,fd.ast.cond_expr,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0) and
(std.mem.indexOf(u8,trimSrc(tree,fd.ast.cond_expr),"<=")!=null or std.mem.indexOf(u8,trimSrc(tree,fd.ast.cond_expr),">=")!=null) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,vb.name)==0) return true;}}}}}
if (ptg==.@"for" or ptg==.for_simple or ptg==.@"while" or ptg==.while_simple or ptg==.while_cont) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(pn),tree.lastToken(pn),va.name)!=0 or
countVarMutationsInSpanV44(tree,tree.firstToken(pn),tree.lastToken(pn),vb.name)!=0) crossed=true;}anc=par;}}}}}}}}
// Case B: `(~@as(U, K)) -% va` on RHS of `(va > ~@as(U, K)) or ...`
if (tree.nodeTag(lu)==.bit_not and tree.nodeTag(ru)==.identifier) {if (z256(sem,f_scope,ru)) |va_b| {const bn_in=unwrapGrouped(tree,tree.nodeData(lu).node);if (isAsNonNegLit(sem,bn_in)) |asl| {if (std.mem.eql(u8,sem.canonType(asl.ty),va_b.uty)) {var anc:u32=@intFromEnum(sub_node);while (sem.parents[anc]!=0) : (anc=sem.parents[anc]) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn:Ast.Node.Index=@enumFromInt(par);if (tree.nodeTag(pn)==.bool_or) {const ol,const or_r=tree.nodeData(pn).node_and_node;const olu=unwrapGrouped(tree,ol);if (sub_tok>=tree.firstToken(or_r) and sub_last_tok<=tree.lastToken(or_r) and
countVarMutationsInSpanV44(tree,tree.firstToken(pn),sub_last_tok,va_b.name)==0 and
tree.nodeTag(olu)==.greater_than) {const cl,const cr=tree.nodeData(olu).node_and_node;if (z232(sem,unwrapGrouped(tree,cl),va_b.name,va_b.decl_first_tok) and
std.mem.eql(u8,trimSrc(tree,unwrapGrouped(tree,cr)),trimSrc(tree,lu))) return true;}}}}}}}return false;}fn z188(sem:*const SemanticIndex,sub_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(sub_node);if (tree.nodeTag(sub_node)!=.sub_wrap) return false;if (z147(tree,sem.parents,ni)) return false;const sub_tok=tree.firstToken(sub_node);const sub_last_tok=tree.lastToken(sub_node);const f_scope=sem.enclosingFn(sub_tok) orelse return false;if (f_scope.is_generic) return false;const sl,const sr=tree.nodeData(sub_node).node_and_node;const lu=unwrapGrouped(tree,sl);const ru=unwrapGrouped(tree,sr);if (z195(sem,f_scope,sub_node,lu,ru)) return true;if (z191(sem,f_scope,sub_node,lu,ru)) return true;if (tree.nodeTag(lu)==.identifier) {if (z256(sem,f_scope,lu)) |va| {if (z51(sem,ru,va.uty)) |k_lit| {if (k_lit==0) return false;const max_p=z237(va.uty) orelse return false;if (k_lit > max_p) return false;const va_rk49=portableUnsignedRankV45(va.uty) orelse return false;if (k_lit>=2 and va_rk49<3) return false;if (va.is_for_range_cap) {const ff=tree.fullFor(@enumFromInt(va.decl_node)) orelse return false;if (ff.inline_token==null and ff.ast.inputs.len==1) {
const inp0=unwrapGrouped(tree,ff.ast.inputs[0]);if (tree.nodeTag(inp0)==.for_range) {const r_lo,const r_hi_opt=tree.nodeData(inp0).node_and_opt_node;if (r_hi_opt.unwrap()!=null) {const lo_u=unwrapGrouped(tree,r_lo);if (isNonNegLitNode(tree,lo_u)) {if (parseNonNegIntOrCharLit(trimSrc(tree,lo_u))) |lo_v| {if (lo_v>=k_lit) return true;}}}}}}var anc:u32=ni;var crossed_mut_loop=false;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) return false;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,sub_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) return false;
if (!crossed_mut_loop and ptag==.bool_and) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (sub_tok>=tree.firstToken(or_r) and sub_last_tok<=tree.lastToken(or_r)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),sub_last_tok,va.name)==0 and
z28(sem,ol,va.name,va.decl_first_tok,k_lit,0)){return true;}}}if (!crossed_mut_loop and ptag==.bool_or) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (sub_tok>=tree.firstToken(or_r) and sub_last_tok<=tree.lastToken(or_r)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),sub_last_tok,va.name)==0 and
z36(sem,ol,va.name,va.decl_first_tok,k_lit,0)){return true;}}}if (!crossed_mut_loop) {if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none) {if (sub_tok>=tree.firstToken(wh.ast.then_expr) and sub_last_tok<=tree.lastToken(wh.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),tree.lastToken(wh.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.then_expr),sub_last_tok,va.name)==0 and
(z28(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,k_lit,0) or
z99(sem,f_scope,pn_par,wh,va,k_lit))){return true;}}}}}
if (ptag==.@"for" or ptag==.for_simple or ptag==.@"while" or ptag==.while_simple or ptag==.while_cont) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)!=0) {crossed_mut_loop=true;}}if (!crossed_mut_loop) {if (tree.fullIf(pn_par)) |fif| {if (fif.payload_token==null and fif.error_token==null) {if (z122(tree,fif.ast.then_expr) and sub_tok>=tree.firstToken(fif.ast.then_expr) and sub_last_tok<=tree.lastToken(fif.ast.then_expr)) {const out_s50=z247(tree,sem.parents,ni);const p_s50=sem.parents[out_s50];var end_th50:u32=sub_last_tok;if (p_s50!=0 and tree.nodeTag(@enumFromInt(p_s50))==.assign) {const al50,const ar50=tree.nodeData(@enumFromInt(p_s50)).node_and_node;if (@intFromEnum(ar50)==out_s50 and z232(sem,unwrapGrouped(tree,al50),va.name,va.decl_first_tok) and tree.firstToken(@enumFromInt(p_s50)) > 0) {end_th50=tree.firstToken(@enumFromInt(p_s50)) - 1;}}if (countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.then_expr),end_th50,va.name)==0 and
z28(sem,fif.ast.cond_expr,va.name,va.decl_first_tok,k_lit,0)){return true;}}if (fif.ast.else_expr.unwrap()) |ee| {if ((z122(tree,ee) or va_rk49>=3) and sub_tok>=tree.firstToken(ee) and sub_last_tok<=tree.lastToken(ee)) {const cu=unwrapGrouped(tree,fif.ast.cond_expr);if (tree.nodeTag(cu)!=.bool_and and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(ee),sub_last_tok,va.name)==0 and
z36(sem,cu,va.name,va.decl_first_tok,k_lit,0)){return true;}}}}}}if (z122(tree,pn_par) and tree.firstToken(pn_par)>=f_scope.body_first_tok and tree.lastToken(pn_par)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn_par)) |stmts| {var tidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {tidx_opt=idx;break;}}if (tidx_opt) |tidx| {const end_mut_tok=tree.lastToken(stmts[tidx]);for (stmts[0..tidx]) |st| {if (!va.is_param and va.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif_dom| {if (fif_dom.ast.else_expr.unwrap()==null and z213(tree,fif_dom.ast.then_expr)) {if (z36(sem,fif_dom.ast.cond_expr,va.name,va.decl_first_tok,k_lit,0) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,va.name)==0){return true;}}}}}}}anc=par;}return false;}}}const va=z256(sem,f_scope,lu) orelse return false;const vb=z256(sem,f_scope,ru) orelse return false;if (va.decl_first_tok==vb.decl_first_tok or !std.mem.eql(u8,va.uty,vb.uty)) return false;const vab_rk49=portableUnsignedRankV45(va.uty) orelse return false;var anc:u32=ni;var crossed_loop=false;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) return false;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,sub_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) return false;
if (!crossed_loop and ptag==.bool_and) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (sub_tok>=tree.firstToken(or_r) and sub_last_tok<=tree.lastToken(or_r)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),sub_last_tok,vb.name)==0 and
z27(sem,ol,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0)){return true;}}}if (!crossed_loop and ptag==.bool_or) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (sub_tok>=tree.firstToken(or_r) and sub_last_tok<=tree.lastToken(or_r)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),sub_last_tok,vb.name)==0 and
z35(sem,ol,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0)){return true;}}}if (!crossed_loop) {if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none) {if (sub_tok>=tree.firstToken(wh.ast.then_expr) and sub_last_tok<=tree.lastToken(wh.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),tree.lastToken(wh.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),tree.lastToken(wh.ast.cond_expr),vb.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.then_expr),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.then_expr),sub_last_tok,vb.name)==0 and
z27(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0)){return true;}}}}}
if (ptag==.@"for" or ptag==.for_simple or ptag==.@"while" or ptag==.while_simple or ptag==.while_cont) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)!=0 or
countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),vb.name)!=0){crossed_loop=true;}}if (!crossed_loop) {if (tree.fullIf(pn_par)) |fif| {if (fif.payload_token==null and fif.error_token==null) {if ((z122(tree,fif.ast.then_expr) or vab_rk49>=3) and sub_tok>=tree.firstToken(fif.ast.then_expr) and sub_last_tok<=tree.lastToken(fif.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),vb.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.then_expr),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.then_expr),sub_last_tok,vb.name)==0 and
z27(sem,fif.ast.cond_expr,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0)){return true;}}if (fif.ast.else_expr.unwrap()) |ee| {if ((z122(tree,ee) or vab_rk49>=3) and sub_tok>=tree.firstToken(ee) and sub_last_tok<=tree.lastToken(ee)) {const cu=unwrapGrouped(tree,fif.ast.cond_expr);if (tree.nodeTag(cu)!=.bool_and and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),vb.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(ee),sub_last_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(ee),sub_last_tok,vb.name)==0 and
z35(sem,cu,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0)){return true;}}}}}}if (z122(tree,pn_par) and tree.firstToken(pn_par)>=f_scope.body_first_tok and tree.lastToken(pn_par)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn_par)) |stmts| {var tidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {tidx_opt=idx;break;}}if (tidx_opt) |tidx| {const end_mut_tok=tree.lastToken(stmts[tidx]);for (stmts[0..tidx]) |st| {if (!va.is_param and va.decl_last_tok>=tree.firstToken(st)) continue;if (!vb.is_param and vb.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif_dom| {if (fif_dom.ast.else_expr.unwrap()==null and z213(tree,fif_dom.ast.then_expr)) {if (z35(sem,fif_dom.ast.cond_expr,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,vb.name)==0){return true;}}}}}}}anc=par;}return false;}fn z34(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,max_allowed:u128,depth:usize,) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;return z34(sem,l,v_name,decl_first_tok,max_allowed,depth + 1) or
z34(sem,r,v_name,decl_first_tok,max_allowed,depth + 1);}switch (ctag) {.less_or_equal,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_or_equal) lu else ru;const c_side=if (ctag==.less_or_equal) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;const cv=z51(sem,c_side,exactStaticType(sem,v_side,0)) orelse return false;return cv<=max_allowed;},.less_than,.greater_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_than) lu else ru;const c_side=if (ctag==.less_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;const cv=z51(sem,c_side,exactStaticType(sem,v_side,0)) orelse return false;return cv > 0 and (cv - 1)<=max_allowed;},else=>return false,}}fn z29(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,max_allowed:u128,depth:usize,) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {
const l,const r=tree.nodeData(u).node_and_node;return z29(sem,l,v_name,decl_first_tok,max_allowed,depth + 1) or
z29(sem,r,v_name,decl_first_tok,max_allowed,depth + 1);}switch (ctag) {.greater_than,.less_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_than) lu else ru;const c_side=if (ctag==.greater_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;const cv=z51(sem,c_side,exactStaticType(sem,v_side,0)) orelse return false;return cv<=max_allowed;},.greater_or_equal,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_or_equal) lu else ru;const c_side=if (ctag==.greater_or_equal) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;const cv=z51(sem,c_side,exactStaticType(sem,v_side,0)) orelse return false;return cv > 0 and (cv - 1)<=max_allowed;},else=>return false,}}fn z102(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,vty:[]const u8,mut_span_first:u32,mut_span_last:u32,depth:usize,) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);
if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;return z102(sem,l,v_name,decl_first_tok,vty,mut_span_first,mut_span_last,depth + 1) or
z102(sem,r,v_name,decl_first_tok,vty,mut_span_first,mut_span_last,depth + 1);}const v_rank=portableUnsignedRankV45(vty) orelse return false;switch (ctag) {.less_than,.greater_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_than) lu else ru;const r_side=if (ctag==.less_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return false;if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(r_side),tree.lastToken(r_side),v_name)) return false;if (!z173(sem,r_side)) return false;if (tree.nodeTag(r_side)==.identifier) {const rnm=tree.getNodeSource(r_side);const f_sc=sem.enclosingFn(mut_span_first) orelse return false;if (z90(tree,rnm,f_sc.body_first_tok,f_sc.body_last_tok)) return false;if (countVarMutationsInSpanV44(tree,mut_span_first,mut_span_last,rnm)!=0) return false;}const rty=exactStaticType(sem,r_side,0) orelse return false;const r_rank=portableUnsignedRankV45(rty) orelse return false;return r_rank<=v_rank;},else=>return false,}}fn z187(sem:*const SemanticIndex,bin_ni:u32,is_mul:bool,var_node:Ast.Node.Index,kv:u128,) bool {const tree=sem.tree;
if (tree.nodeTag(var_node)!=.identifier) return false;if (z150(tree,sem.parents,bin_ni)) return false;const bin_node:Ast.Node.Index=@enumFromInt(bin_ni);const op_tok=tree.firstToken(bin_node);const op_last_tok=tree.lastToken(bin_node);const f_scope=sem.enclosingFn(op_tok) orelse return false;if (f_scope.is_generic) return false;const va=z256(sem,f_scope,var_node) orelse return false;if (va.is_for_range_cap) return false;const max_p=z237(va.uty) orelse return false;const max_v_opt:?u128=if (is_mul)
(if (kv==0) max_p else max_p / kv)
else
(if (kv<=max_p) max_p - kv else null);const check_sym_plus1=(!is_mul and kv==1);if (max_v_opt==null and !check_sym_plus1) return false;if (va.is_const and !va.is_param and va.init_node!=0) {if (max_v_opt) |max_v| {if (z5(sem,@enumFromInt(va.init_node),0)) |cmv| {if (cmv<=max_v) return true;}}}var anc:u32=bin_ni;var crossed_mut_loop=false;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) return false;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,op_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) return false;
if (!crossed_mut_loop and ptag==.bool_and) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (op_tok>=tree.firstToken(or_r) and op_last_tok<=tree.lastToken(or_r)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),op_last_tok,va.name)==0) {if (max_v_opt) |max_v| {if (z34(sem,ol,va.name,va.decl_first_tok,max_v,0)) return true;}if (check_sym_plus1 and z102(sem,ol,va.name,va.decl_first_tok,va.uty,tree.firstToken(pn_par),op_last_tok,0)) return true;}}}if (!crossed_mut_loop and ptag==.bool_or) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (op_tok>=tree.firstToken(or_r) and op_last_tok<=tree.lastToken(or_r)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),op_last_tok,va.name)==0) {if (max_v_opt) |max_v| {if (z29(sem,ol,va.name,va.decl_first_tok,max_v,0)) return true;}}}}if (!crossed_mut_loop) {if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none) {if (op_tok>=tree.firstToken(wh.ast.then_expr) and op_last_tok<=tree.lastToken(wh.ast.then_expr)) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),tree.lastToken(wh.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.then_expr),op_last_tok,va.name)==0){if (max_v_opt) |max_v| {if (z34(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,max_v,0)) return true;}if (check_sym_plus1 and z102(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,va.uty,tree.firstToken(pn_par),tree.lastToken(pn_par),0)) return true;}}}}}
if (ptag==.@"for" or ptag==.for_simple or ptag==.@"while" or ptag==.while_simple or ptag==.while_cont) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)!=0) {crossed_mut_loop=true;}}if (!crossed_mut_loop) {if (tree.fullIf(pn_par)) |fif| {if (fif.payload_token==null and fif.error_token==null) {if (z122(tree,fif.ast.then_expr) and op_tok>=tree.firstToken(fif.ast.then_expr) and op_last_tok<=tree.lastToken(fif.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),op_last_tok,va.name)==0) {if (max_v_opt) |max_v| {if (z34(sem,fif.ast.cond_expr,va.name,va.decl_first_tok,max_v,0)) return true;}if (check_sym_plus1 and z102(sem,fif.ast.cond_expr,va.name,va.decl_first_tok,va.uty,tree.firstToken(fif.ast.cond_expr),op_last_tok,0)) return true;}}if (fif.ast.else_expr.unwrap()) |ee| {if (z122(tree,ee) and op_tok>=tree.firstToken(ee) and op_last_tok<=tree.lastToken(ee)) {const cu=unwrapGrouped(tree,fif.ast.cond_expr);if (tree.nodeTag(cu)!=.bool_or and tree.nodeTag(cu)!=.bool_and and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(ee),op_last_tok,va.name)==0){if (max_v_opt) |max_v| {if (z29(sem,cu,va.name,va.decl_first_tok,max_v,0)) return true;}}}}}}}if (z122(tree,pn_par) and tree.firstToken(pn_par)>=f_scope.body_first_tok and tree.lastToken(pn_par)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn_par)) |stmts| {var tidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {tidx_opt=idx;break;}}if (tidx_opt) |tidx| {const end_mut_tok=tree.lastToken(stmts[tidx]);for (stmts[0..tidx]) |st| {if (!va.is_param and va.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif_dom| {if (fif_dom.ast.else_expr.unwrap()==null and z177(tree,fif_dom.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,va.name)==0) {if (max_v_opt) |max_v| {if (z29(sem,fif_dom.ast.cond_expr,va.name,va.decl_first_tok,max_v,0)) return true;}}}}}}}}anc=par;}return false;}fn z186(sem:*const SemanticIndex,dec_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(dec_node);if (tree.nodeTag(dec_node)!=.assign_sub_wrap) return false;
const dl,const dr=tree.nodeData(dec_node).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (tree.nodeTag(dlu)!=.identifier) return false;const is_lit_rhs=isNonNegLitNode(tree,dru);if (!z196(tree,sem.parents[ni],ni,is_lit_rhs)) return false;const dec_tok=tree.firstToken(dec_node);const f_scope=sem.enclosingFn(dec_tok) orelse return false;if (f_scope.is_generic) return false;const va=z256(sem,f_scope,dlu) orelse return false;if (va.is_param or va.is_const) return false;const vd=tree.fullVarDecl(@enumFromInt(va.decl_node)) orelse return false;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return false;const max_p=z237(va.uty) orelse return false;if (is_lit_rhs) {const k_lit=parseNonNegIntOrCharLit(trimSrc(tree,dru)) orelse return false;if (k_lit < 2 or k_lit > max_p) return false;var anc:u32=ni;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) return false;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,dec_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) return false;
if (ptag==.@"for" or ptag==.for_simple) return false;
if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token!=null or wh.payload_token!=null or wh.error_token!=null or wh.ast.else_expr!=.none) return false;if (dec_tok>=tree.firstToken(wh.ast.cond_expr) and dec_tok<=tree.lastToken(wh.ast.cond_expr)) return false;const in_then=dec_tok>=tree.firstToken(wh.ast.then_expr) and dec_tok<=tree.lastToken(wh.ast.then_expr);const in_cont=if (wh.ast.cont_expr.unwrap()) |ce| (dec_tok>=tree.firstToken(ce) and dec_tok<=tree.lastToken(ce)) else false;if (!in_then and !in_cont) return false;if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)!=1) return false;return z28(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,k_lit,0);}if (tree.fullIf(pn_par)) |fif| {if (dec_tok>=tree.firstToken(fif.ast.cond_expr) and dec_tok<=tree.lastToken(fif.ast.cond_expr)) return false;if (fif.payload_token==null and fif.error_token==null) {if (dec_tok>=tree.firstToken(fif.ast.then_expr) and dec_tok<=tree.lastToken(fif.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)==1 and
z28(sem,fif.ast.cond_expr,va.name,va.decl_first_tok,k_lit,0)){return true;}}}}if (z122(tree,pn_par) and tree.firstToken(pn_par)>=f_scope.body_first_tok and tree.lastToken(pn_par)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn_par)) |stmts| {var tidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {tidx_opt=idx;break;}}if (tidx_opt) |tidx| {const end_mut_tok=tree.lastToken(stmts[tidx]);for (stmts[0..tidx]) |st| {if (va.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif_dom| {if (fif_dom.ast.else_expr.unwrap()==null and z177(tree,fif_dom.ast.then_expr)) {if (z36(sem,fif_dom.ast.cond_expr,va.name,va.decl_first_tok,k_lit,0) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,va.name)==1){return true;}}}}}}}anc=par;}return false;}const vb=z256(sem,f_scope,dru) orelse return false;if (va.decl_first_tok==vb.decl_first_tok or !std.mem.eql(u8,va.uty,vb.uty)) return false;var anc:u32=ni;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) return false;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,dec_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) return false;
if (ptag==.@"for" or ptag==.for_simple) return false;
if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token!=null or wh.payload_token!=null or wh.error_token!=null or wh.ast.else_expr!=.none) return false;if (dec_tok < tree.firstToken(wh.ast.then_expr) or dec_tok > tree.lastToken(wh.ast.then_expr)) return false;if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)!=1) return false;if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),vb.name)!=0) return false;return z27(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0);}if (tree.fullIf(pn_par)) |fif| {if (dec_tok>=tree.firstToken(fif.ast.cond_expr) and dec_tok<=tree.lastToken(fif.ast.cond_expr)) return false;if (fif.payload_token==null and fif.error_token==null) {if (dec_tok>=tree.firstToken(fif.ast.then_expr) and dec_tok<=tree.lastToken(fif.ast.then_expr)) {if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)==1 and
countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),vb.name)==0 and
z27(sem,fif.ast.cond_expr,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0)){return true;}}}}if (z122(tree,pn_par) and tree.firstToken(pn_par)>=f_scope.body_first_tok and tree.lastToken(pn_par)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn_par)) |stmts| {var tidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {tidx_opt=idx;break;}}if (tidx_opt) |tidx| {const end_mut_tok=tree.lastToken(stmts[tidx]);for (stmts[0..tidx]) |st| {if (va.decl_last_tok>=tree.firstToken(st)) continue;if (!vb.is_param and vb.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif_dom| {if (fif_dom.ast.else_expr.unwrap()==null and z177(tree,fif_dom.ast.then_expr)) {if (z35(sem,fif_dom.ast.cond_expr,va.name,va.decl_first_tok,vb.name,vb.decl_first_tok,0) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,va.name)==1 and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,vb.name)==0){return true;}}}}}}}anc=par;}return false;}fn z213(tree:*const Ast,raw_br:Ast.Node.Index) bool {const br=unwrapGrouped(tree,raw_br);const btag=tree.nodeTag(br);
if (btag==.@"return") return true;
if (z122(tree,br) and tree.tokenTag(tree.firstToken(br))==.l_brace) {var sb:[2]Ast.Node.Index=undefined;const sts=tree.blockStatements(&sb,br) orelse return false;if (sts.len==0) return false;
return tree.nodeTag(unwrapGrouped(tree,sts[sts.len - 1]))==.@"return";
}return false;}fn z51(sem:*const SemanticIndex,raw_n:Ast.Node.Index,peer_uty:?[]const u8) ?u128 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);if (isNonNegLitNode(tree,u)) return parseNonNegIntOrCharLit(trimSrc(tree,u));if (tree.nodeTag(u)==.identifier) {const uty=peer_uty orelse return null;const urk=portableUnsignedRankV45(uty) orelse return null;if (urk < 3) return null;const nm=tree.getNodeSource(u);const ri=sem.resolveIdent(tree.firstToken(u),nm) orelse return null;if (ri.shadowed or ri.is_param or !ri.decl.is_const or ri.decl.init_node==0 or ri.decl.is_for_elem_capture) return null;if (z66(sem,@enumFromInt(ri.decl.init_node),0)) return null;const cv=z53(sem,u,0) orelse return null;if (ri.decl.ty_str.len > 0) {const cty=sem.canonType(ri.decl.ty_str);
if (std.mem.eql(u8,cty,"i32")) {
if (cv > 0x7FFF_FFFF) return null;
} else if (!std.mem.eql(u8,cty,uty) and !std.mem.eql(u8,cty,"comptime_int")) {
return null;}}return cv;}return null;}fn z106(sem:*const SemanticIndex,raw_n:Ast.Node.Index,depth:usize) ?[]const u8 {if (depth > 8) return null;if (exactStaticType(sem,raw_n,0)) |ety| {if (portableUnsignedRankV45(ety)!=null) return ety;return null;}const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);switch (tree.nodeTag(u)) {.sub,.sub_wrap,.add,.add_wrap,.mul,.mul_wrap=>{const l,const r=tree.nodeData(u).node_and_node;const lt=z106(sem,l,depth + 1);const rt=z106(sem,r,depth + 1);if (lt!=null and rt!=null and std.mem.eql(u8,lt.?,rt.?)) return lt.?;if (lt!=null and (portableUnsignedRankV45(lt.?) orelse 0)>=3) {if (z51(sem,r,lt.?)) |kv| {if (kv<=(z237(lt.?) orelse 0)) return lt.?;}}if (rt!=null and (portableUnsignedRankV45(rt.?) orelse 0)>=3 and tree.nodeTag(u)!=.sub and tree.nodeTag(u)!=.sub_wrap) {if (z51(sem,l,rt.?)) |kv| {if (kv<=(z237(rt.?) orelse 0)) return rt.?;}}return null;},else=>return null,
}}fn z171(sem:*const SemanticIndex,raw_n:Ast.Node.Index) bool {const tree=sem.tree;const nf=tree.firstToken(raw_n);const nl=tree.lastToken(raw_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf<nf or kl>nl) continue;switch (tree.nodeTag(kn)) {.identifier=>{const inm=tree.getNodeSource(kn);if (sem.resolveIdent(kf,inm)) |ri| {
if (std.mem.indexOf(u8,ri.decl.ty_str,"volatile")!=null) return false;
}},
.number_literal,.char_literal,.grouped_expression,.unwrap_optional,.array_access,.field_access,
.add,.add_wrap,.sub,.sub_wrap,.mul,.mul_wrap,.mod,
.bit_and,.bit_or,.bit_xor,.shl,.shr,.bit_not,
.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,
.bool_and,.bool_or,.bool_not,.@"if",.if_simple=>{},
.builtin_call,.builtin_call_two,.builtin_call_comma,.builtin_call_two_comma=>{var bb:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bb,kn) orelse return false;
if (std.mem.eql(u8,bc.name,"@min") and bc.params.len==2 and idx!=@intFromEnum(raw_n)) {
const out_m=z247(tree,sem.parents,@intCast(idx));const pm=sem.parents[out_m];if (pm==0 or pm<@intFromEnum(raw_n)) return false;var bp:[2]Ast.Node.Index=undefined;const bcp=z283(tree,&bp,@enumFromInt(pm)) orelse return false;
if (!std.mem.eql(u8,bcp.name,"@as") or bcp.params.len!=2 or @intFromEnum(bcp.params[1])!=out_m) return false;
if (portableUnsignedRankV45(sem.canonType(trimSrc(tree,bcp.params[0])))==null) return false;
} else if (!std.mem.eql(u8,bc.name,"@as") and !std.mem.eql(u8,bc.name,"@intCast") and !std.mem.eql(u8,bc.name,"@intFromBool")) return false;
},
else=>return false,
}}return true;}fn z0(v:u128) u128 {if (v==0) return 0;const lz=@clz(v);const bits:u8=@intCast(128 - lz);if (bits>=128) return std.math.maxInt(u128);return (@as(u128,1) << @intCast(bits)) - 1;}fn z66(sem:*const SemanticIndex,raw_n:Ast.Node.Index,depth:usize) bool {if (depth > 16) return true;const tree=sem.tree;const nf=tree.firstToken(raw_n);const nl=tree.lastToken(raw_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf<nf or kl>nl) continue;switch (tree.nodeTag(kn)) {.call,.call_comma,.call_one,.call_one_comma,.deref,.array_access,.unwrap_optional=>return true,
.identifier=>{const nm=tree.getNodeSource(kn);
if (std.mem.eql(u8,nm,"true") or std.mem.eql(u8,nm,"false")) continue;
if (sem.resolveIdent(kf,nm)) |ri| {if (ri.shadowed or ri.is_param or !ri.decl.is_const or ri.decl.init_node==0 or ri.decl.is_for_elem_capture) return true;const dt=if (ri.decl.decl_node!=0 and ri.decl.decl_node<tree.nodes.len) tree.nodeTag(@enumFromInt(ri.decl.decl_node)) else .root;
if (dt==.@"for" or dt==.for_simple) return true;
if (z66(sem,@enumFromInt(ri.decl.init_node),depth+1)) return true;}},
else=>{},
}}return false;}fn z53(sem:*const SemanticIndex,raw_n:Ast.Node.Index,depth:usize) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);if (isNonNegLitNode(tree,u)) {return parseNonNegIntOrCharLit(trimSrc(tree,u));}switch (tree.nodeTag(u)) {.identifier=>{const nm=tree.getNodeSource(u);const ri=sem.resolveIdent(tree.firstToken(u),nm) orelse return null;if (ri.shadowed or ri.is_param or !ri.decl.is_const or ri.decl.init_node==0 or ri.decl.is_for_elem_capture) return null;const dtag=if (ri.decl.decl_node!=0 and ri.decl.decl_node < tree.nodes.len) tree.nodeTag(@enumFromInt(ri.decl.decl_node)) else .root;
if (dtag==.@"for" or dtag==.for_simple) return null;
if (ri.decl.ty_str.len > 0) {const cty=sem.canonType(ri.decl.ty_str);
if (portableUnsignedRankV45(cty)==null and !std.mem.eql(u8,cty,"comptime_int") and
!std.mem.eql(u8,cty,"i32") and !std.mem.eql(u8,cty,"i64") and !std.mem.eql(u8,cty,"isize")){
return null;}}return z53(sem,@enumFromInt(ri.decl.init_node),depth + 1);},.add=>{const l,const r=tree.nodeData(u).node_and_node;const lv=z53(sem,l,depth + 1) orelse return null;const rv=z53(sem,r,depth + 1) orelse return null;return std.math.add(u128,lv,rv) catch null;},.sub=>{const l,const r=tree.nodeData(u).node_and_node;const lv=z53(sem,l,depth + 1) orelse return null;const rv=z53(sem,r,depth + 1) orelse return null;return if (lv>=rv) lv - rv else null;},.mul=>{const l,const r=tree.nodeData(u).node_and_node;const lv=z53(sem,l,depth + 1) orelse return null;const rv=z53(sem,r,depth + 1) orelse return null;return std.math.mul(u128,lv,rv) catch null;},.shl=>{const l,const r=tree.nodeData(u).node_and_node;const lv=z53(sem,l,depth + 1) orelse return null;const rv=z53(sem,r,depth + 1) orelse return null;if (rv>=120) return null;return std.math.shlExact(u128,lv,@intCast(rv)) catch null;},else=>return null,}}fn z284(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,depth:usize) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {
const l,const r=tree.nodeData(u).node_and_node;const ml=z284(sem,l,v_name,decl_first_tok,depth + 1);const mr=z284(sem,r,v_name,decl_first_tok,depth + 1);if (ml!=null and mr!=null) return @min(ml.?,mr.?);return ml orelse mr;}if (ctag==.less_than or ctag==.greater_than) {const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_than) lu else ru;const c_side=if (ctag==.less_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return null;return z53(sem,c_side,0);}return null;}fn z39(sem:*const SemanticIndex,ce:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32) ?u128 {const tree=sem.tree;const cu=unwrapGrouped(tree,ce);const ctag=tree.nodeTag(cu);if (ctag==.assign_add or ctag==.assign_add_wrap) {const l,const r=tree.nodeData(cu).node_and_node;if (!z232(sem,unwrapGrouped(tree,l),v_name,decl_first_tok)) return null;const kv=z53(sem,r,0) orelse return null;return if (kv>=1) kv else null;}if (z122(tree,cu)) {var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,cu) orelse return null;var found:?u128=null;for (stmts) |st| {const su=unwrapGrouped(tree,st);
const stag=tree.nodeTag(su);if (stag==.assign_add or stag==.assign_add_wrap) {const l,const r=tree.nodeData(su).node_and_node;if (z232(sem,unwrapGrouped(tree,l),v_name,decl_first_tok)) {if (found!=null) return null;const kv=z53(sem,r,0) orelse return null;if (kv==0) return null;found=kv;}}}return found;}return null;}fn z244(tree:*const Ast,first_tok:u32,last_tok:u32) bool {var t=first_tok;while (t<=last_tok and t < tree.tokens.len) :(t += 1) {const tg=tree.tokens.items(.tag)[t];if (tg==.keyword_break or tg==.keyword_return) return false;}return true;}fn z269(sem:*const SemanticIndex,st:Ast.Node.Index,va:ResolvedLocalUnsignedV46) ?u128 {const tree=sem.tree;const su=unwrapGrouped(tree,st);const stag=tree.nodeTag(su);if (stag==.assign) {const l,const r=tree.nodeData(su).node_and_node;if (z232(sem,unwrapGrouped(tree,l),va.name,va.decl_first_tok)) {return z53(sem,r,0);}}if (z122(tree,su) and tree.tokenTag(tree.firstToken(su))==.l_brace and z244(tree,tree.firstToken(su),tree.lastToken(su))) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,su)) |stmts| {if (stmts.len > 0) {var cur_lo:?u128=null;for (stmts) |inner_st| {if (z269(sem,inner_st,va)) |lo_i| {cur_lo=lo_i;
} else if (countVarMutationsInSpanV44(tree,tree.firstToken(inner_st),tree.lastToken(inner_st),va.name)!=0) {cur_lo=null;}}return cur_lo;}}}if (tree.fullWhile(su)) |wh_prev| {if (wh_prev.inline_token==null and wh_prev.payload_token==null and wh_prev.error_token==null and wh_prev.ast.else_expr==.none) {const ce_prev=wh_prev.ast.cont_expr.unwrap() orelse return null;const step_p=z39(sem,ce_prev,va.name,va.decl_first_tok) orelse return null;if (countVarMutationsInSpanV44(tree,tree.firstToken(su),tree.lastToken(su),va.name)!=1) return null;if (!z244(tree,tree.firstToken(wh_prev.ast.then_expr),tree.lastToken(wh_prev.ast.then_expr))) return null;const ctag_p=tree.nodeTag(unwrapGrouped(tree,wh_prev.ast.cond_expr));if (ctag_p==.less_than or ctag_p==.greater_than) {if (z284(sem,wh_prev.ast.cond_expr,va.name,va.decl_first_tok,0)) |hi_p| {const max_p=z237(va.uty) orelse return null;if (hi_p > 0 and (std.math.add(u128,hi_p - 1,step_p) catch return null)<=max_p) {return hi_p;}}}}}return null;}fn z99(sem:*const SemanticIndex,f_scope:FnScopeInfo,wh_node:Ast.Node.Index,wh:Ast.full.While,va:ResolvedLocalUnsignedV46,k_need:u128,) bool {const tree=sem.tree;if (va.is_param or va.is_const) return false;
const max_p=z237(va.uty) orelse return false;const ce=wh.ast.cont_expr.unwrap() orelse return false;const step_k=z39(sem,ce,va.name,va.decl_first_tok) orelse return false;if (countVarMutationsInSpanV44(tree,tree.firstToken(wh_node),tree.lastToken(wh_node),va.name)!=1) return false;const hi_c=z284(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,0) orelse return false;if (hi_c==0) return false;if ((std.math.add(u128,hi_c - 1,step_k) catch return false) > max_p) return false;const wh_ni:u32=@intFromEnum(wh_node);const blk_par=sem.parents[wh_ni];if (blk_par==0) return false;const blk_node:Ast.Node.Index=@enumFromInt(blk_par);if (tree.firstToken(blk_node) < f_scope.body_first_tok or tree.lastToken(blk_node) > f_scope.body_last_tok) return false;var cur_lo:?u128=null;var can_dom_walk=false;if (z122(tree,blk_node)) {var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,blk_node) orelse return false;var widx_opt:?usize=null;for (stmts,0..) |st,idx| { if (@intFromEnum(st)==wh_ni) { widx_opt=idx;break;}}const widx=widx_opt orelse return false;for (stmts[0..widx]) |st| {if (va.decl_node==@intFromEnum(st)) {
cur_lo=if (va.init_node!=0) z53(sem,@enumFromInt(va.init_node),0) else null;continue;}if (z269(sem,st,va)) |lo_s| { cur_lo=lo_s;} else if (countVarMutationsInSpanV44(tree,tree.firstToken(st),tree.lastToken(st),va.name)!=0) { cur_lo=null;}}if (cur_lo==null and stmts.len > 0 and va.decl_last_tok < tree.firstToken(stmts[0])) can_dom_walk=true;} else if (tree.fullSwitchCase(blk_node)!=null or tree.fullIf(blk_node)!=null) {if (va.decl_last_tok < tree.firstToken(wh_node)) can_dom_walk=true;} else return false;if (cur_lo==null and can_dom_walk and va.decl_node!=0 and va.init_node!=0) {const decl_blk_ni=sem.parents[va.decl_node];if (decl_blk_ni!=0 and z122(tree,@enumFromInt(decl_blk_ni)) and
tree.firstToken(@enumFromInt(decl_blk_ni))>=f_scope.body_first_tok and
tree.lastToken(@enumFromInt(decl_blk_ni))<=f_scope.body_last_tok){var child_ni:u32=wh_ni;var anc=sem.parents[wh_ni];var ok_dom=false;while (anc!=0) {if (anc==f_scope.fn_node) break;const an:Ast.Node.Index=@enumFromInt(anc);const atg=tree.nodeTag(an);
if (atg==.@"while" or atg==.while_simple or atg==.while_cont or atg==.@"for" or atg==.for_simple or atg==.@"defer" or atg==.@"errdefer" or atg==.fn_decl) break;
if (tree.fullSwitch(an)) |fsw| {if (fsw.label_token!=null) break;if (countVarMutationsInSpanV44(tree,tree.firstToken(fsw.ast.condition),tree.lastToken(fsw.ast.condition),va.name)!=0) break;} else if (tree.fullSwitchCase(an)) |fsc| {if (@intFromEnum(fsc.ast.target_expr)!=child_ni) break;var bad_v=false;for (fsc.ast.values) |vn| {if (countVarMutationsInSpanV44(tree,tree.firstToken(vn),tree.lastToken(vn),va.name)!=0) { bad_v=true;break;}}if (bad_v or sem.parents[anc]==0 or tree.fullSwitch(@enumFromInt(sem.parents[anc]))==null) break;} else if (tree.fullIf(an)) |fif_a| {if (fif_a.payload_token!=null or fif_a.error_token!=null) break;if (countVarMutationsInSpanV44(tree,tree.firstToken(fif_a.ast.cond_expr),tree.lastToken(fif_a.ast.cond_expr),va.name)!=0) break;const in_th=(@intFromEnum(fif_a.ast.then_expr)==child_ni);const in_el=if (fif_a.ast.else_expr.unwrap()) |ee_a| (@intFromEnum(ee_a)==child_ni) else false;if (!in_th and !in_el) break;} else if (z122(tree,an)) {if (tree.tokenTag(tree.firstToken(an))!=.l_brace) break;var abuf:[2]Ast.Node.Index=undefined;const astmts=tree.blockStatements(&abuf,an) orelse break;var c_idx:?usize=null;var d_idx:usize=0;for (astmts,0..) |ast,si| {
if (@intFromEnum(ast)==va.decl_node) d_idx=si + 1;if (@intFromEnum(ast)==child_ni) { c_idx=si;break;}}const ci=c_idx orelse break;if (anc==decl_blk_ni and d_idx==0) break;var bad_st=false;for (astmts[d_idx..ci]) |ast| {if (countVarMutationsInSpanV44(tree,tree.firstToken(ast),tree.lastToken(ast),va.name)!=0) { bad_st=true;break;}}if (bad_st) break;if (anc==decl_blk_ni) { ok_dom=true;break;}} else break;child_ni=anc;anc=sem.parents[anc];}if (ok_dom) cur_lo=z53(sem,@enumFromInt(va.init_node),0);}}return if (cur_lo) |lo_f| (lo_f>=k_need and lo_f<=max_p) else false;}fn z257(sem:*const SemanticIndex,raw_rhs:Ast.Node.Index,v_name:[]const u8) ?u128 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_rhs);if (!z171(sem,u)) return null;if (z53(sem,u,0)) |cv| {if (!hasAnyIdentRefInTokenRange(tree,tree.firstToken(u),tree.lastToken(u),v_name)) return cv;}switch (tree.nodeTag(u)) {.bit_and=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (!hasAnyIdentRefInTokenRange(tree,tree.firstToken(ru),tree.lastToken(ru),v_name)) {if (z53(sem,ru,0)) |mr| return mr;}
if (!hasAnyIdentRefInTokenRange(tree,tree.firstToken(lu),tree.lastToken(lu),v_name)) {if (z53(sem,lu,0)) |ml| return ml;}return null;},.mod=>{_,const r=tree.nodeData(u).node_and_node;const ru=unwrapGrouped(tree,r);if (!hasAnyIdentRefInTokenRange(tree,tree.firstToken(ru),tree.lastToken(ru),v_name)) {if (z53(sem,ru,0)) |mr| {if (mr>=1) return mr - 1;}if (exactStaticType(sem,ru,0)) |rty| {
if (std.mem.eql(u8,rty,"u8")) return 255;
if (std.mem.eql(u8,rty,"u16")) return 65535;}}
return null;},else=>return null,}}fn z282(sem:*const SemanticIndex,f_scope:FnScopeInfo,va:ResolvedLocalUnsignedV46) ?u128 {if (va.is_param or va.is_const or va.init_node==0) return null;const tree=sem.tree;if (z90(tree,va.name,f_scope.body_first_tok,f_scope.body_last_tok)) return null;const vd=tree.fullVarDecl(@enumFromInt(va.decl_node)) orelse return null;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return null;var max_seen=z257(sem,@enumFromInt(va.init_node),va.name) orelse return null;const mut_total=countVarMutationsInSpanV44(tree,f_scope.body_first_tok,f_scope.body_last_tok,va.name);if (mut_total==0) return max_seen;var assign_found:usize=0;for (0..tree.nodes.len) |ni_usize| {const n_idx:Ast.Node.Index=@enumFromInt(ni_usize);const ftok=tree.firstToken(n_idx);if (ftok < f_scope.body_first_tok or ftok > f_scope.body_last_tok) continue;if (tree.nodeTag(n_idx)==.assign) {const al,const ar=tree.nodeData(n_idx).node_and_node;const alu=unwrapGrouped(tree,al);if (z232(sem,alu,va.name,va.decl_first_tok)) {assign_found += 1;const rhs_max=z257(sem,ar,va.name) orelse return null;if (rhs_max > max_seen) max_seen=rhs_max;}}}if (assign_found!=mut_total) return null;
const max_p=z237(va.uty) orelse return null;return if (max_seen<=max_p) max_seen else null;}fn z38(sem:*const SemanticIndex,f_scope:FnScopeInfo,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,span_first_tok:u32,span_last_tok:u32,depth:usize,) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_and) {const l,const r=tree.nodeData(u).node_and_node;const ml=z38(sem,f_scope,l,v_name,decl_first_tok,span_first_tok,span_last_tok,depth + 1);const mr=z38(sem,f_scope,r,v_name,decl_first_tok,span_first_tok,span_last_tok,depth + 1);if (ml!=null and mr!=null) return @min(ml.?,mr.?);return ml orelse mr;}switch (ctag) {.less_or_equal,.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_or_equal) lu else ru;const c_side=if (ctag==.less_or_equal) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return null;if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(c_side),tree.lastToken(c_side),v_name)) return null;if (z53(sem,c_side,0)) |cv| return cv;if (tree.nodeTag(c_side)==.identifier) {
const rnm=tree.getNodeSource(c_side);if (z90(tree,rnm,f_scope.body_first_tok,f_scope.body_last_tok)) return null;if (countVarMutationsInSpanV44(tree,span_first_tok,span_last_tok,rnm)!=0) return null;return z64(sem,f_scope,tree.firstToken(c_side),tree.lastToken(c_side),c_side,depth + 1);}return null;},.less_than,.greater_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.less_than) lu else ru;const c_side=if (ctag==.less_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return null;if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(c_side),tree.lastToken(c_side),v_name)) return null;if (z53(sem,c_side,0)) |cv| {return if (cv>=1) cv - 1 else null;}if (tree.nodeTag(c_side)==.identifier) {const rnm=tree.getNodeSource(c_side);if (z90(tree,rnm,f_scope.body_first_tok,f_scope.body_last_tok)) return null;if (countVarMutationsInSpanV44(tree,span_first_tok,span_last_tok,rnm)!=0) return null;if (z64(sem,f_scope,tree.firstToken(c_side),tree.lastToken(c_side),c_side,depth + 1)) |cm| {return if (cm>=1) cm - 1 else 0;}}return null;},else=>return null,}}
fn z63(sem:*const SemanticIndex,raw_u:Ast.Node.Index,depth:usize) ?u128 {if (depth > 4) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_u);const fi=tree.fullIf(u) orelse return null;if (fi.payload_token!=null or fi.error_token!=null) return null;const else_n=fi.ast.else_expr.unwrap() orelse return null;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);const then_u=unwrapGrouped(tree,fi.ast.then_expr);const else_u=unwrapGrouped(tree,else_n);const ctag=tree.nodeTag(cond_u);if (ctag==.greater_than or ctag==.greater_or_equal) {const cl,const cr=tree.nodeData(cond_u).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (z171(sem,clu) and std.mem.eql(u8,trimSrc(tree,clu),trimSrc(tree,else_u))) {if (exactStaticType(sem,else_u,0)) |ety| {if (portableUnsignedRankV45(ety)!=null) {const kc=z53(sem,cru,0) orelse return null;const kt=z53(sem,then_u,0) orelse return null;const ceil_c=if (ctag==.greater_or_equal) (if (kc>=1) kc - 1 else 0) else kc;return @max(kt,ceil_c);}}}} else if (ctag==.less_than or ctag==.less_or_equal) {const cl,const cr=tree.nodeData(cond_u).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);
if (z171(sem,clu) and std.mem.eql(u8,trimSrc(tree,clu),trimSrc(tree,then_u))) {if (exactStaticType(sem,then_u,0)) |ety| {if (portableUnsignedRankV45(ety)!=null) {const kc=z53(sem,cru,0) orelse return null;const ke=z53(sem,else_u,0) orelse return null;const ceil_c=if (ctag==.less_than) (if (kc>=1) kc - 1 else 0) else kc;return @max(ke,ceil_c);}}}
// 2-stage clamp: `if (E < LO) LO else if (E > HI) HI else E`
if (z53(sem,then_u,0)) |kt| {if (z63(sem,else_u,depth + 1)) |m_hi| {return @max(kt,m_hi);}}}return null;}fn z21(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,v_name:[]const u8,decl_first_tok:u32,depth:usize,) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;const ml=z21(sem,l,v_name,decl_first_tok,depth + 1);const mr=z21(sem,r,v_name,decl_first_tok,depth + 1);if (ml!=null and mr!=null) return @min(ml.?,mr.?);return ml orelse mr;}switch (ctag) {.greater_than,.less_than=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_than) lu else ru;const c_side=if (ctag==.greater_than) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return null;if (z53(sem,c_side,0)) |cv| return cv;if (z171(sem,c_side) and !hasAnyIdentRefInTokenRange(tree,tree.firstToken(c_side),tree.lastToken(c_side),v_name)) {if (exactStaticType(sem,c_side,0)) |cty| return z79(cty);}return null;},.greater_or_equal,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;
const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const v_side=if (ctag==.greater_or_equal) lu else ru;const c_side=if (ctag==.greater_or_equal) ru else lu;if (!z232(sem,v_side,v_name,decl_first_tok)) return null;if (z53(sem,c_side,0)) |cv| return if (cv>=1) cv - 1 else null;if (z171(sem,c_side) and !hasAnyIdentRefInTokenRange(tree,tree.firstToken(c_side),tree.lastToken(c_side),v_name)) {if (exactStaticType(sem,c_side,0)) |cty| {if (z79(cty)) |fc| return if (fc>=1) fc - 1 else null;}}return null;},else=>return null,}}fn z241(cur:?u128,cand:?u128) ?u128 {if (cand) |c| {return if (cur) |x| @min(x,c) else c;}return cur;}fn z79(ty:[]const u8) ?u128 {
if (std.mem.eql(u8,ty,"u8")) return 0xFF;
if (std.mem.eql(u8,ty,"u16")) return 0xFFFF;
if (std.mem.eql(u8,ty,"u32")) return 0xFFFF_FFFF;
if (std.mem.eql(u8,ty,"u64")) return 0xFFFF_FFFF_FFFF_FFFF;
if (std.mem.eql(u8,ty,"u128")) return std.math.maxInt(u128);
return null;}fn z64(sem:*const SemanticIndex,f_scope:FnScopeInfo,use_tok:u32,use_last_tok:u32,raw_e:Ast.Node.Index,depth:usize,) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_e);if (!z171(sem,u)) return null;if (isNonNegLitNode(tree,u)) {return parseNonNegIntOrCharLit(trimSrc(tree,u));}var best:?u128=null;const ety_opt=z106(sem,u,0);if (ety_opt) |ety| {if (portableUnsignedRankV45(ety)==null) return null;best=z241(best,z79(ety));}var b_call:[2]Ast.Node.Index=undefined;if (z283(tree,&b_call,u)) |bc| {
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) {
const dst_t=sem.canonType(trimSrc(tree,bc.params[0]));const dst_max=z237(dst_t) orelse return null;const inner=unwrapGrouped(tree,bc.params[1]);if (isNonNegLitNode(tree,inner)) return null;var b_min49:[2]Ast.Node.Index=undefined;if (z283(tree,&b_min49,inner)) |bc_min| {
if (std.mem.eql(u8,bc_min.name,"@min") and bc_min.params.len==2) {
const m0=z64(sem,f_scope,use_tok,use_last_tok,bc_min.params[0],depth + 1);const m1=z64(sem,f_scope,use_tok,use_last_tok,bc_min.params[1],depth + 1);if (z241(m0,m1)) |mv| {if (mv<=dst_max) return z241(best,mv);}return best;}}var m_in=z64(sem,f_scope,use_tok,use_last_tok,inner,depth + 1);if (exactStaticType(sem,inner,0)) |ity| {if (portableUnsignedRankV45(ity)==null) return null;const itag47=tree.nodeTag(inner);if (itag47==.identifier or itag47==.array_access or itag47==.field_access) m_in=z241(m_in,z79(ity));}if (m_in) |mv| {if (mv<=dst_max) return z241(best,mv);}return best;}return best;}
if (tree.nodeTag(u)==.@"if" or tree.nodeTag(u)==.if_simple) {
if (ety_opt!=null) {if (z5(sem,u,0)) |cm| {best=z241(best,cm);}if (z63(sem,u,0)) |cm50| {best=z241(best,cm50);}}if (tree.fullIf(u)) |fif_e| {if (fif_e.payload_token==null and fif_e.error_token==null) {if (fif_e.ast.else_expr.unwrap()) |ee_e| {var bi_t:[2]Ast.Node.Index=undefined;if (z283(tree,&bi_t,unwrapGrouped(tree,fif_e.ast.then_expr))==null and z283(tree,&bi_t,unwrapGrouped(tree,ee_e))==null) {const mt=z64(sem,f_scope,use_tok,use_last_tok,fif_e.ast.then_expr,depth + 1);const me=z64(sem,f_scope,use_tok,use_last_tok,ee_e,depth + 1);if (mt!=null and me!=null) best=z241(best,@max(mt.?,me.?));}}}}}switch (tree.nodeTag(u)) {.identifier=>{if (z53(sem,u,depth + 1)) |cv| {return z241(best,cv);}if (ety_opt==null) return null;const va=z256(sem,f_scope,u) orelse return best;best=z241(best,z79(va.uty));if (va.is_for_range_cap) {if (tree.fullFor(@enumFromInt(va.decl_node))) |ff| {if (ff.inline_token==null and ff.ast.inputs.len==1) {const inp0=unwrapGrouped(tree,ff.ast.inputs[0]);if (tree.nodeTag(inp0)==.for_range) {_,const r_hi_opt=tree.nodeData(inp0).node_and_opt_node;if (r_hi_opt.unwrap()) |r_hi| {const ub_r=z85(sem,f_scope,va.decl_node,r_hi);if (ub_r.hi_opt) |hi_v| {
best=z241(best,if (hi_v>=1) hi_v - 1 else 0);}}}}}return best;}if (va.is_const and !va.is_param and va.init_node!=0) {const in_src48=tree.getNodeSource(@enumFromInt(va.init_node));
if (std.mem.indexOf(u8,in_src48,"@min")==null and std.mem.indexOf(u8,in_src48,"@max")==null) {
best=z241(best,z5(sem,@enumFromInt(va.init_node),0));}best=z241(best,z64(sem,f_scope,va.decl_first_tok,va.decl_last_tok,@enumFromInt(va.init_node),depth + 1));}if (!va.is_param and !va.is_const) {best=z241(best,z282(sem,f_scope,va));if (depth < 4) best=z241(best,z44(sem,f_scope,va,use_tok,use_last_tok,depth + 1));}var anc:u32=@intFromEnum(u);var crossed_mut_loop=false;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,use_tok)) break;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) break;
if (!crossed_mut_loop and ptag==.bool_and) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (use_tok>=tree.firstToken(or_r) and use_last_tok<=tree.lastToken(or_r) and
countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),use_last_tok,va.name)==0){best=z241(best,z38(sem,f_scope,ol,va.name,va.decl_first_tok,tree.firstToken(pn_par),use_last_tok,depth + 1));}}if (!crossed_mut_loop and ptag==.bool_or) {const ol,const or_r=tree.nodeData(pn_par).node_and_node;if (use_tok>=tree.firstToken(or_r) and use_last_tok<=tree.lastToken(or_r) and
countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),use_last_tok,va.name)==0){best=z241(best,z21(sem,ol,va.name,va.decl_first_tok,depth + 1));}}if (!crossed_mut_loop) {if (tree.fullWhile(pn_par)) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none) {if (use_tok>=tree.firstToken(wh.ast.then_expr) and use_last_tok<=tree.lastToken(wh.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),tree.lastToken(wh.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.then_expr),use_last_tok,va.name)==0){best=z241(best,z38(sem,f_scope,wh.ast.cond_expr,va.name,va.decl_first_tok,tree.firstToken(pn_par),tree.lastToken(pn_par),depth + 1));}}}}
if (ptag==.@"for" or ptag==.for_simple or ptag==.@"while" or ptag==.while_simple or ptag==.while_cont) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(pn_par),tree.lastToken(pn_par),va.name)!=0) {crossed_mut_loop=true;}}if (!crossed_mut_loop) {if (tree.fullIf(pn_par)) |fif| {if (fif.payload_token==null and fif.error_token==null) {if (use_tok>=tree.firstToken(fif.ast.then_expr) and use_last_tok<=tree.lastToken(fif.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),use_last_tok,va.name)==0){best=z241(best,z38(sem,f_scope,fif.ast.cond_expr,va.name,va.decl_first_tok,tree.firstToken(fif.ast.cond_expr),use_last_tok,depth + 1));}if (fif.ast.else_expr.unwrap()) |ee| {if (use_tok>=tree.firstToken(ee) and use_last_tok<=tree.lastToken(ee)) {const cu=unwrapGrouped(tree,fif.ast.cond_expr);if (tree.nodeTag(cu)!=.bool_or and tree.nodeTag(cu)!=.bool_and and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(fif.ast.cond_expr),va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(ee),use_last_tok,va.name)==0){best=z241(best,z21(sem,cu,va.name,va.decl_first_tok,depth + 1));}}}}}}if (z122(tree,pn_par) and tree.firstToken(pn_par)>=f_scope.body_first_tok and tree.lastToken(pn_par)<=f_scope.body_last_tok) {var sbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sbuf,pn_par)) |stmts| {var tidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {tidx_opt=idx;break;}}if (tidx_opt) |tidx| {const end_mut_tok=tree.lastToken(stmts[tidx]);for (stmts[0..tidx]) |st| {if (!va.is_param and va.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fif_dom| {if (fif_dom.ast.else_expr.unwrap()==null and z213(tree,fif_dom.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_mut_tok,va.name)==0){best=z241(best,z21(sem,fif_dom.ast.cond_expr,va.name,va.decl_first_tok,depth + 1));}}}if (!crossed_mut_loop and !va.is_param and !va.is_const) {var back_i:usize=tidx;while (back_i > 0) {back_i -= 1;const bst=stmts[back_i];const bsu=unwrapGrouped(tree,bst);if (tree.nodeTag(bsu)==.assign) {const al_b,const ar_b=tree.nodeData(bsu).node_and_node;if (z232(sem,unwrapGrouped(tree,al_b),va.name,va.decl_first_tok) and
!hasAnyIdentRefInTokenRange(tree,tree.firstToken(ar_b),tree.lastToken(ar_b),va.name) and
countVarMutationsInSpanV44(tree,tree.lastToken(bst) + 1,use_last_tok,va.name)==0){best=z241(best,z64(sem,f_scope,tree.firstToken(bst),tree.lastToken(bst),ar_b,depth + 1));break;}}}}}}}anc=par;}return best;},.bit_and=>{if (ety_opt==null) return null;const l,const r=tree.nodeData(u).node_and_node;const ml=z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1);const mr=z64(sem,f_scope,use_tok,use_last_tok,r,depth + 1);return z241(best,z241(ml,mr));},.bit_or,.bit_xor=>{if (ety_opt==null) return null;const l,const r=tree.nodeData(u).node_and_node;var bx_b:[2]Ast.Node.Index=undefined;if (z283(tree,&bx_b,unwrapGrouped(tree,l))!=null or z283(tree,&bx_b,unwrapGrouped(tree,r))!=null) return best;const ml=z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse return best;const mr=z64(sem,f_scope,use_tok,use_last_tok,r,depth + 1) orelse return best;return z241(best,z0(@max(ml,mr)));},.shl=>{const ety=ety_opt orelse return null;const rk=portableUnsignedRankV45(ety) orelse return null;const max_u=z237(ety) orelse return null;const max_sh:u128=if (rk==1) 7 else if (rk==2) 15 else if (rk<=4) 31 else if (rk==5) 63 else 127;const l,const r=tree.nodeData(u).node_and_node;var sh_e=unwrapGrouped(tree,r);
var bc_sh:[2]Ast.Node.Index=undefined;if (z283(tree,&bc_sh,sh_e)) |bcs| {
if (std.mem.eql(u8,bcs.name,"@intCast") and bcs.params.len==1) {
const s_in=unwrapGrouped(tree,bcs.params[0]);if (exactStaticType(sem,s_in,0)) |sty| {if (portableUnsignedRankV45(sty)!=null) sh_e=s_in;}}}const ms=z64(sem,f_scope,use_tok,use_last_tok,sh_e,depth + 1) orelse return best;if (ms > max_sh) return best;var ml_opt=z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1);if (ml_opt==null) {var bc_l:[2]Ast.Node.Index=undefined;if (z283(tree,&bc_l,unwrapGrouped(tree,l))) |bcl| {
if (std.mem.eql(u8,bcl.name,"@as") and bcl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(tree,bcl.params[0])),ety)) {
const lin=unwrapGrouped(tree,bcl.params[1]);if (isNonNegLitNode(tree,lin)) {if (parseNonNegIntOrCharLit(trimSrc(tree,lin))) |lv| {if (lv<=max_u) ml_opt=lv;}}}}}const ml=ml_opt orelse return best;if (ml==0) return z241(best,0);if ((128 - @clz(ml)) + ms > 128) return best;const shifted=ml << @intCast(ms);return if (shifted<=max_u) z241(best,shifted) else best;},.mod=>{if (ety_opt==null) return null;_,const r=tree.nodeData(u).node_and_node;if (z53(sem,r,depth + 1)) |mr| {if (mr>=1) best=z241(best,mr - 1);}return best;},.shr=>{if (ety_opt==null) return null;const l,const r=tree.nodeData(u).node_and_node;const sh=z53(sem,r,depth + 1) orelse return best;if (sh>=128) return z241(best,0);const ml=z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse return best;return z241(best,ml >> @intCast(sh));},.add,.add_wrap=>{if (tree.nodeTag(u)==.add_wrap) {const al50,const ar50=tree.nodeData(u).node_and_node;var baw50:[2]Ast.Node.Index=undefined;if (z283(tree,&baw50,unwrapGrouped(tree,al50))!=null or z283(tree,&baw50,unwrapGrouped(tree,ar50))!=null) return null;}const ety=ety_opt orelse return null;const max_u=z237(ety) orelse return null;const l,const r=tree.nodeData(u).node_and_node;
const ml=z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse return null;const mr=z64(sem,f_scope,use_tok,use_last_tok,r,depth + 1) orelse return null;const s=std.math.add(u128,ml,mr) catch return null;return if (s<=max_u) z241(best,s) else null;},.mul,.mul_wrap=>{const ety=ety_opt orelse return null;const max_u=z237(ety) orelse return null;const l,const r=tree.nodeData(u).node_and_node;const ml=z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse return null;const mr=z64(sem,f_scope,use_tok,use_last_tok,r,depth + 1) orelse return null;const p=std.math.mul(u128,ml,mr) catch return null;return if (p<=max_u) z241(best,p) else null;},.sub=>{if (ety_opt==null) return null;const l,_=tree.nodeData(u).node_and_node;return z241(best,z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1));},.sub_wrap=>{if (ety_opt==null) return null;const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);if (isNonNegLitNode(tree,lu)) {if (parseNonNegIntOrCharLit(trimSrc(tree,lu))) |kl| {if (z64(sem,f_scope,use_tok,use_last_tok,r,depth + 1)) |mr| {if (mr<=kl) return z241(best,kl);}}}if (z188(sem,u)) {return z241(best,z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1));}return null;
},else=>return best,}}fn z105(sem:*const SemanticIndex,bin_ni:u32,bin_node:Ast.Node.Index) ?[]const u8 {const tree=sem.tree;const bin_l,const bin_r=tree.nodeData(bin_node).node_and_node;const both_bare_lits=isNonNegLitNode(tree,unwrapGrouped(tree,bin_l)) and isNonNegLitNode(tree,unwrapGrouped(tree,bin_r));const out_ni=z247(tree,sem.parents,bin_ni);const par=sem.parents[out_ni];var pure_lit_sink_uty:?[]const u8=null;if (par!=0) {const pn:Ast.Node.Index=@enumFromInt(par);if (tree.fullVarDecl(pn)) |vd| {if (vd.ast.type_node.unwrap()) |tn| {const cty=sem.canonType(trimSrc(tree,tn));if (portableUnsignedRankV45(cty)==null) return null;if (both_bare_lits and vd.ast.init_node.unwrap()!=null and @intFromEnum(vd.ast.init_node.unwrap().?)==out_ni) pure_lit_sink_uty=cty;}}
if (tree.nodeTag(pn)==.@"return") {
if (sem.enclosingFn(tree.firstToken(bin_node))) |fs| {if (fs.payload_ret_ty.len>0) {const rty=sem.canonType(fs.payload_ret_ty);if (portableUnsignedRankV45(rty)==null) return null;if (both_bare_lits) pure_lit_sink_uty=rty;}}}}if (z106(sem,bin_node,0)) |ety| return ety;return pure_lit_sink_uty;}fn z148(tree:*const Ast,parents:[]const u32,start_ni:u32) bool {var cur=parents[start_ni];var g:usize=0;while (cur!=0 and g<16) : (g+=1) {const pn:Ast.Node.Index=@enumFromInt(cur);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon,.fn_decl=>return false,
.div,.mod=>return true,
else=>{},
}cur=parents[cur];}return false;}fn z158(tree:*const Ast,raw_n:Ast.Node.Index,depth:usize) bool {if (depth>6) return false;const u=unwrapGrouped(tree,raw_n);const tg=tree.nodeTag(u);if (tg==.mul or tg==.mul_wrap) return true;if (tg==.add or tg==.add_wrap) {const l,const r=tree.nodeData(u).node_and_node;return z158(tree,l,depth+1) and z158(tree,r,depth+1);}return false;}fn z151(tree:*const Ast,parents:[]const u32,start_ni:u32) bool {var prev:u32=start_ni;var cur=parents[start_ni];var guard:usize=0;while (cur!=0 and guard < 64) :(guard += 1) {const pn:Ast.Node.Index=@enumFromInt(cur);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon,.fn_decl=>return false,
.array_access=>{_,const idx_n=tree.nodeData(pn).node_and_node;if (prev==@intFromEnum(idx_n)) return false;},
.shl,.shl_sat,.shr,.builtin_call,.builtin_call_two,.builtin_call_comma,.builtin_call_two_comma=>return true,
else=>{},}prev=cur;cur=parents[cur];}return false;}fn z227(sem:*const SemanticIndex,f_scope:FnScopeInfo,lo_va:ResolvedLocalUnsignedV46,shr_u:Ast.Node.Index) ?ResolvedLocalUnsignedV46 {const tree=sem.tree;if (tree.nodeTag(shr_u)!=.shr) return null;const sl,const sr=tree.nodeData(shr_u).node_and_node;const kv=z53(sem,sr,0) orelse return null;if (kv < 1 or kv>=128) return null;const sub_u=unwrapGrouped(tree,sl);const stg=tree.nodeTag(sub_u);if (stg!=.sub and !(stg==.sub_wrap and z188(sem,sub_u))) return null;const hl,const hr=tree.nodeData(sub_u).node_and_node;if (!z232(sem,unwrapGrouped(tree,hr),lo_va.name,lo_va.decl_first_tok)) return null;const hi_va=z256(sem,f_scope,unwrapGrouped(tree,hl)) orelse return null;if (hi_va.decl_first_tok==lo_va.decl_first_tok or !std.mem.eql(u8,hi_va.uty,lo_va.uty)) return null;return hi_va;}fn z198(sem:*const SemanticIndex,f_scope:FnScopeInfo,bin_ni:u32,bin_node:Ast.Node.Index,uty:[]const u8,lu:Ast.Node.Index,ru:Ast.Node.Index) bool {const tree=sem.tree;const op_tok=tree.firstToken(bin_node);const op_last_tok=tree.lastToken(bin_node);const bty=exactStaticType(sem,bin_node,0) orelse uty;if (!std.mem.eql(u8,bty,uty)) return false;
// 1. Direct unsigned midpoint `lo + ((hi - lo) >> k)` (k >= 1)
if (tree.nodeTag(lu)==.identifier) {if (z256(sem,f_scope,lu)) |lo_va| {if (std.mem.eql(u8,lo_va.uty,uty) and z227(sem,f_scope,lo_va,ru)!=null) return true;}}if (tree.nodeTag(ru)==.identifier) {if (z256(sem,f_scope,ru)) |lo_va| {if (std.mem.eql(u8,lo_va.uty,uty) and z227(sem,f_scope,lo_va,lu)!=null) return true;}}
// 2. `mid + 1` inside `lo < hi` when `const mid = lo + ((hi - lo) >> k)` (k >= 1)
if (tree.nodeTag(lu)==.identifier and isNonNegLitNode(tree,ru) and (parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse 0)==1) {if (z256(sem,f_scope,lu)) |vm| {if (vm.is_const and !vm.is_param and vm.init_node!=0 and std.mem.eql(u8,vm.uty,uty)) {const minit=unwrapGrouped(tree,@enumFromInt(vm.init_node));if (tree.nodeTag(minit)==.add or tree.nodeTag(minit)==.add_wrap) {const ml,const mr=tree.nodeData(minit).node_and_node;const mlu=unwrapGrouped(tree,ml);const mru=unwrapGrouped(tree,mr);if (tree.nodeTag(mlu)==.identifier) {if (z256(sem,f_scope,mlu)) |lo_va| {if (std.mem.eql(u8,lo_va.uty,uty)) {if (z227(sem,f_scope,lo_va,mru)) |hi_va| {var anc:u32=vm.decl_node;while (sem.parents[anc]!=0) : (anc=sem.parents[anc]) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn,vm.decl_first_tok)) break;if (tree.fullWhile(pn)) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none and
vm.decl_first_tok>=tree.firstToken(wh.ast.then_expr) and op_last_tok<=tree.lastToken(wh.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),vm.decl_last_tok,lo_va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(wh.ast.cond_expr),vm.decl_last_tok,hi_va.name)==0 and
z37(sem,wh.ast.cond_expr,lo_va.name,lo_va.decl_first_tok,hi_va.name,hi_va.decl_first_tok,0)) return true;}if (tree.fullIf(pn)) |fif| {if (fif.payload_token==null and fif.error_token==null and z122(tree,fif.ast.then_expr) and
vm.decl_first_tok>=tree.firstToken(fif.ast.then_expr) and op_last_tok<=tree.lastToken(fif.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),vm.decl_last_tok,lo_va.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),vm.decl_last_tok,hi_va.name)==0 and
z37(sem,fif.ast.cond_expr,lo_va.name,lo_va.decl_first_tok,hi_va.name,hi_va.decl_first_tok,0)) return true;}}}}}}}}}}
// 3. IQ27 capacity-diff guards: `off + c` (`c <= K` under exit `off > (len - K)`, or `c <= K+1` under `off >= (len - K)`),
//    and `cur + i` inside `for (0..src_len) |i|` under exit `src_len > (cap - cur)` or `src_len >= (cap - cur)`
if (tree.nodeTag(lu)==.identifier) {if (z256(sem,f_scope,lu)) |vb| {if (std.mem.eql(u8,vb.uty,uty)) {if (z51(sem,ru,uty)) |c_add| {var anc:u32=bin_ni;var crossed=false;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn,op_tok)) break;const ptg=tree.nodeTag(pn);
if (ptg==.@"defer" or ptg==.@"errdefer" or ptg==.fn_decl) break;
if (!crossed and z122(tree,pn) and tree.firstToken(pn)>=f_scope.body_first_tok and tree.lastToken(pn)<=f_scope.body_last_tok) {var sb:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sb,pn)) |sts| {var ti_o:?usize=null;for (sts,0..) |st,si| { if (@intFromEnum(st)==anc) { ti_o=si;break;}}if (ti_o) |ti| {const end_t=tree.lastToken(sts[ti]);for (sts[0..ti]) |st| {if (!vb.is_param and vb.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fd| {if (fd.ast.else_expr.unwrap()==null and z213(tree,fd.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,vb.name)==0) {if (z19(sem,f_scope,fd.ast.cond_expr,vb,c_add,tree.firstToken(st),end_t,0)) return true;}}}}}}
if (ptg==.@"for" or ptg==.for_simple or ptg==.@"while" or ptg==.while_simple or ptg==.while_cont) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(pn),tree.lastToken(pn),vb.name)!=0) crossed=true;}anc=par;}} else if (tree.nodeTag(ru)==.identifier) {if (z256(sem,f_scope,ru)) |vi| {
if (vi.is_for_range_cap and std.mem.eql(u8,vi.uty,"usize") and std.mem.eql(u8,uty,"usize")) {
if (tree.fullFor(@enumFromInt(vi.decl_node))) |ff| {if (ff.inline_token==null and ff.ast.inputs.len==1) {const inp0=unwrapGrouped(tree,ff.ast.inputs[0]);if (tree.nodeTag(inp0)==.for_range) {const r_lo,const r_hi_opt=tree.nodeData(inp0).node_and_opt_node;if (isNonNegLitNode(tree,unwrapGrouped(tree,r_lo)) and (parseNonNegIntOrCharLit(trimSrc(tree,unwrapGrouped(tree,r_lo))) orelse 1)==0) {if (r_hi_opt.unwrap()) |r_hi| {if (z256(sem,f_scope,unwrapGrouped(tree,r_hi))) |vn| {
if (std.mem.eql(u8,vn.uty,"usize") and countVarMutationsInSpanV44(tree,tree.firstToken(@enumFromInt(vi.decl_node)),op_last_tok,vb.name)==0) {
var anc:u32=vi.decl_node;while (sem.parents[anc]!=0) : (anc=sem.parents[anc]) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn:Ast.Node.Index=@enumFromInt(par);if (z122(tree,pn) and tree.firstToken(pn)>=f_scope.body_first_tok and tree.lastToken(pn)<=f_scope.body_last_tok) {var sb:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sb,pn)) |sts| {var ti_o:?usize=null;for (sts,0..) |st,si| { if (@intFromEnum(st)==anc) { ti_o=si;break;}}if (ti_o) |ti| {const end_t=tree.lastToken(sts[ti]);for (sts[0..ti]) |st| {if (!vb.is_param and vb.decl_last_tok>=tree.firstToken(st)) continue;if (!vn.is_param and vn.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fd| {if (fd.ast.else_expr.unwrap()==null and z213(tree,fd.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,vb.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,vn.name)==0 and
z20(sem,f_scope,fd.ast.cond_expr,vn,vb,tree.firstToken(st),end_t,0)) return true;}}}}}}}}}}}}}}}}}}}
// 4. `(cert_len + 1) + chain_len` under dominating `if ((cert_len > ~@as(U, 1)) or (chain_len > (~@as(U, 1) - cert_len))) return`
if (z178(sem,f_scope,bin_ni,uty,lu,ru)) return true;return false;}fn z19(sem:*const SemanticIndex,f_scope:FnScopeInfo,raw_c:Ast.Node.Index,vb:ResolvedLocalUnsignedV46,c_add:u128,st_tok:u32,end_tok:u32,depth:usize) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_c);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;return z19(sem,f_scope,l,vb,c_add,st_tok,end_tok,depth + 1) or
z19(sem,f_scope,r,vb,c_add,st_tok,end_tok,depth + 1);}switch (ctag) {.greater_than,.less_than,.greater_or_equal,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const is_gt=(ctag==.greater_than or ctag==.greater_or_equal);const b_side=if (is_gt) lu else ru;const s_side=if (is_gt) ru else lu;if (!z232(sem,b_side,vb.name,vb.decl_first_tok)) return false;if (tree.nodeTag(s_side)!=.sub and !(tree.nodeTag(s_side)==.sub_wrap and z188(sem,s_side))) return false;const sl,const sr=tree.nodeData(s_side).node_and_node;const va=z256(sem,f_scope,unwrapGrouped(tree,sl)) orelse return false;if (va.decl_first_tok==vb.decl_first_tok or !std.mem.eql(u8,va.uty,vb.uty)) return false;if (!va.is_param and va.decl_last_tok>=st_tok) return false;if (countVarMutationsInSpanV44(tree,st_tok,end_tok,va.name)!=0) return false;const kv=z51(sem,sr,va.uty) orelse return false;const lim_k=if (ctag==.greater_or_equal or ctag==.less_or_equal) (std.math.add(u128,kv,1) catch kv) else kv;return c_add<=lim_k;},else=>return false,}}
fn z20(sem:*const SemanticIndex,f_scope:FnScopeInfo,raw_c:Ast.Node.Index,vn:ResolvedLocalUnsignedV46,vb:ResolvedLocalUnsignedV46,st_tok:u32,end_tok:u32,depth:usize) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_c);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;return z20(sem,f_scope,l,vn,vb,st_tok,end_tok,depth + 1) or
z20(sem,f_scope,r,vn,vb,st_tok,end_tok,depth + 1);}switch (ctag) {.greater_than,.less_than,.greater_or_equal,.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);const is_gt=(ctag==.greater_than or ctag==.greater_or_equal);const n_side=if (is_gt) lu else ru;const s_side=if (is_gt) ru else lu;if (!z232(sem,n_side,vn.name,vn.decl_first_tok)) return false;if (tree.nodeTag(s_side)!=.sub and !(tree.nodeTag(s_side)==.sub_wrap and z188(sem,s_side))) return false;const sl,const sr=tree.nodeData(s_side).node_and_node;if (!z232(sem,unwrapGrouped(tree,sr),vb.name,vb.decl_first_tok)) return false;const vcap=z256(sem,f_scope,unwrapGrouped(tree,sl)) orelse return false;if (!std.mem.eql(u8,vcap.uty,vb.uty)) return false;if (!vcap.is_param and vcap.decl_last_tok>=st_tok) return false;return countVarMutationsInSpanV44(tree,st_tok,end_tok,vcap.name)==0;},else=>return false,}}fn z178(sem:*const SemanticIndex,f_scope:FnScopeInfo,bin_ni:u32,uty:[]const u8,lu:Ast.Node.Index,ru:Ast.Node.Index) bool {const tree=sem.tree;
// Matches `va + K` or `(va + K) + vb` when dominating exit guard checks `(va > ~@as(U, K)) or (vb > ((~@as(U, K)) - va))`
var va_opt:?ResolvedLocalUnsignedV46=null;var vb_opt:?ResolvedLocalUnsignedV46=null;var k_need:u128=0;if (tree.nodeTag(lu)==.identifier and isNonNegLitNode(tree,ru)) {va_opt=z256(sem,f_scope,lu);k_need=parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse return false;} else if ((tree.nodeTag(lu)==.add or tree.nodeTag(lu)==.add_wrap) and tree.nodeTag(ru)==.identifier) {const al,const ar=tree.nodeData(lu).node_and_node;if (tree.nodeTag(unwrapGrouped(tree,al))==.identifier and isNonNegLitNode(tree,unwrapGrouped(tree,ar))) {va_opt=z256(sem,f_scope,unwrapGrouped(tree,al));vb_opt=z256(sem,f_scope,ru);k_need=parseNonNegIntOrCharLit(trimSrc(tree,unwrapGrouped(tree,ar))) orelse return false;}} else return false;const va=va_opt orelse return false;if (!std.mem.eql(u8,va.uty,uty) or k_need==0) return false;if (vb_opt) |vb| { if (!std.mem.eql(u8,vb.uty,uty)) return false;}var anc:u32=bin_ni;while (sem.parents[anc]!=0) : (anc=sem.parents[anc]) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn:Ast.Node.Index=@enumFromInt(par);if (z122(tree,pn) and tree.firstToken(pn)>=f_scope.body_first_tok and tree.lastToken(pn)<=f_scope.body_last_tok) {var sb:[2]Ast.Node.Index=undefined;
if (tree.blockStatements(&sb,pn)) |sts| {var ti_o:?usize=null;for (sts,0..) |st,si| { if (@intFromEnum(st)==anc) { ti_o=si;break;}}if (ti_o) |ti| {const end_t=tree.lastToken(sts[ti]);for (sts[0..ti]) |st| {if (tree.fullIf(st)) |fd| {if (fd.ast.else_expr.unwrap()==null and z213(tree,fd.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,va.name)==0) {const cu=unwrapGrouped(tree,fd.ast.cond_expr);if (tree.nodeTag(cu)==.bool_or) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(clu)==.greater_than) {const gl,const gr=tree.nodeData(clu).node_and_node;const gru=unwrapGrouped(tree,gr);if (z232(sem,unwrapGrouped(tree,gl),va.name,va.decl_first_tok) and tree.nodeTag(gru)==.bit_not) {if (isAsNonNegLit(sem,unwrapGrouped(tree,tree.nodeData(gru).node))) |asl| {const kv=parseNonNegIntOrCharLit(trimSrc(tree,asl.lit_node)) orelse 0;if (std.mem.eql(u8,sem.canonType(asl.ty),uty) and kv>=k_need) {if (vb_opt==null) return true;const vb=vb_opt.?;if (countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,vb.name)==0 and tree.nodeTag(cru)==.greater_than) {const rgl,const rgr=tree.nodeData(cru).node_and_node;const rgru=unwrapGrouped(tree,rgr);if (z232(sem,unwrapGrouped(tree,rgl),vb.name,vb.decl_first_tok) and
(tree.nodeTag(rgru)==.sub or tree.nodeTag(rgru)==.sub_wrap)) {const sl2,const sr2=tree.nodeData(rgru).node_and_node;if (std.mem.eql(u8,trimSrc(tree,unwrapGrouped(tree,sl2)),trimSrc(tree,gru)) and
z232(sem,unwrapGrouped(tree,sr2),va.name,va.decl_first_tok)) return true;}}}}}}}}}}}}}}return false;}fn z44(sem:*const SemanticIndex,f_scope:FnScopeInfo,va:ResolvedLocalUnsignedV46,use_tok:u32,use_last_tok:u32,depth:usize) ?u128 {const tree=sem.tree;
// Case 1: Coupled `i = 0; j = 0; while (i < Hi) : ({ i += 1; j +%= S; })` -> inside body `j <= (Hi - 1) * S`
// Find enclosing while or for containing use_tok
for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);if (tree.firstToken(kn)<=use_tok and tree.lastToken(kn)>=use_last_tok) {if (tree.fullWhile(kn)) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none and
use_tok>=tree.firstToken(wh.ast.then_expr) and use_last_tok<=tree.lastToken(wh.ast.then_expr)) {if (z43(sem,f_scope,@intCast(idx),wh,va)) |wm| return wm;}}}}
// Case 2: Bounded non-negative `for (0..N)` accumulator `va`
if (z84(sem,f_scope,va,null,depth)) |tot| return tot;return null;}fn z43(sem:*const SemanticIndex,f_scope:FnScopeInfo,wh_ni:u32,wh:Ast.full.While,vj:ResolvedLocalUnsignedV46) ?u128 {const tree=sem.tree;const max_p=z237(vj.uty) orelse return null;const ce=wh.ast.cont_expr.unwrap() orelse return null;if (!z122(tree,ce) or tree.tokenTag(tree.firstToken(ce))!=.l_brace) return null;var cb:[2]Ast.Node.Index=undefined;const csts=tree.blockStatements(&cb,ce) orelse return null;if (csts.len!=2) return null;const s0=unwrapGrouped(tree,csts[0]);const s1=unwrapGrouped(tree,csts[1]);if ((tree.nodeTag(s0)!=.assign_add and tree.nodeTag(s0)!=.assign_add_wrap) or
(tree.nodeTag(s1)!=.assign_add and tree.nodeTag(s1)!=.assign_add_wrap)) return null;const i_l,const i_r=tree.nodeData(s0).node_and_node;const j_l,const j_r=tree.nodeData(s1).node_and_node;if (!z232(sem,unwrapGrouped(tree,j_l),vj.name,vj.decl_first_tok)) return null;const vi=z256(sem,f_scope,unwrapGrouped(tree,i_l)) orelse return null;if (vi.is_param or vi.is_const or vi.decl_first_tok==vj.decl_first_tok) return null;if ((z53(sem,i_r,0) orelse 0)!=1) return null;const step_j=z53(sem,j_r,0) orelse return null;if (step_j==0) return null;const hi_i=z284(sem,wh.ast.cond_expr,vi.name,vi.decl_first_tok,0) orelse return null;if (hi_i==0 or hi_i > (z237(vi.uty) orelse 0)) return null;const wh_n:Ast.Node.Index=@enumFromInt(wh_ni);if (countVarMutationsInSpanV44(tree,tree.firstToken(wh_n),tree.lastToken(wh_n),vi.name)!=1) return null;if (countVarMutationsInSpanV44(tree,tree.firstToken(wh_n),tree.lastToken(wh_n),vj.name)!=1) return null;const blk_par=sem.parents[wh_ni];if (blk_par==0 or !z122(tree,@enumFromInt(blk_par))) return null;var sb:[2]Ast.Node.Index=undefined;const sts=tree.blockStatements(&sb,@enumFromInt(blk_par)) orelse return null;var widx_o:?usize=null;
for (sts,0..) |st,si| { if (@intFromEnum(st)==wh_ni) { widx_o=si;break;}}const widx=widx_o orelse return null;var i_init:?u128=null;var j_init:?u128=null;for (sts[0..widx]) |st| {if (vi.decl_node==@intFromEnum(st)) { i_init=if (vi.init_node!=0) z53(sem,@enumFromInt(vi.init_node),0) else null;continue;}if (vj.decl_node==@intFromEnum(st)) { j_init=if (vj.init_node!=0) z53(sem,@enumFromInt(vj.init_node),0) else null;continue;}if (z269(sem,st,vi)) |li| i_init=li else if (countVarMutationsInSpanV44(tree,tree.firstToken(st),tree.lastToken(st),vi.name)!=0) i_init=null;if (z269(sem,st,vj)) |lj| j_init=lj else if (countVarMutationsInSpanV44(tree,tree.firstToken(st),tree.lastToken(st),vj.name)!=0) j_init=null;}if ((i_init orelse 1)!=0 or (j_init orelse 1)!=0) return null;const end_j=std.math.mul(u128,hi_i,step_j) catch return null;if (end_j > max_p) return null;return std.math.mul(u128,hi_i - 1,step_j) catch null;}fn z84(sem:*const SemanticIndex,f_scope:FnScopeInfo,va:ResolvedLocalUnsignedV46,req_inc_ni:?u32,depth:usize) ?u128 {if (depth > 4) return null;const tree=sem.tree;if (va.is_param or va.is_const or va.decl_node==0 or va.init_node==0) return null;
if (z90(tree,va.name,f_scope.body_first_tok,f_scope.body_last_tok)) return null;const vd=tree.fullVarDecl(@enumFromInt(va.decl_node)) orelse return null;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return null;const max_p=z237(va.uty) orelse return null;const init_max=z64(sem,f_scope,va.decl_first_tok,va.decl_last_tok,@enumFromInt(va.init_node),depth + 1) orelse return null;const decl_blk_ni=sem.parents[va.decl_node];if (decl_blk_ni==0 or !z122(tree,@enumFromInt(decl_blk_ni))) return null;
// Scan all mutations of va.name in the entire function: zero defer/errdefer, all must lie inside a single range `for` loop!
var target_for_ni:u32=0;var per_iter_sum:u128=0;var saw_req=false;for (1..tree.nodes.len) |idx| {const mn:Ast.Node.Index=@enumFromInt(idx);const ftok=tree.firstToken(mn);const ltok=tree.lastToken(mn);if (ftok < f_scope.body_first_tok or ltok > f_scope.body_last_tok) continue;const mtg=tree.nodeTag(mn);if (mtg==.assign_destructure) {if (hasAnyIdentRefInTokenRange(tree,ftok,ltok,va.name)) return null;continue;}switch (mtg) {.assign,.assign_add,.assign_add_sat,.assign_add_wrap,.assign_bit_and,.assign_bit_or,.assign_bit_xor,.assign_div,.assign_mod,.assign_mul,.assign_mul_sat,.assign_mul_wrap,.assign_shl,.assign_shl_sat,.assign_shr,.assign_sub,.assign_sub_sat,.assign_sub_wrap=>{const ml,const mr=tree.nodeData(mn).node_and_node;const mlu=unwrapGrouped(tree,ml);if (tree.nodeTag(mlu)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(mlu),va.name)) continue;if (mtg!=.assign_add and mtg!=.assign_add_wrap) return null;if (req_inc_ni!=null and req_inc_ni.?==@as(u32,@intCast(idx))) saw_req=true;if (!z171(sem,mr) or hasAnyIdentRefInTokenRange(tree,tree.firstToken(mr),tree.lastToken(mr),va.name)) return null;
// Walk from mn up to decl_blk_ni: must cross EXACTLY ONE loop, and that loop must be a range `for`!
var cur:u32=@intCast(idx);var found_for:u32=0;while (sem.parents[cur]!=0) : (cur=sem.parents[cur]) {const par=sem.parents[cur];if (par==decl_blk_ni) break;if (par==f_scope.fn_node) return null;const pn:Ast.Node.Index=@enumFromInt(par);if (tree.fullSwitch(pn)) |fsw| { if (fsw.label_token!=null) return null;}const ptg=tree.nodeTag(pn);
if (ptg==.@"defer" or ptg==.@"errdefer" or ptg==.fn_decl or ptg==.@"while" or ptg==.while_simple or ptg==.while_cont) return null;
if (ptg==.@"for" or ptg==.for_simple) {
if (found_for!=0) return null;found_for=par;}}if (found_for==0) return null;if (target_for_ni==0) target_for_ni=found_for else if (target_for_ni!=found_for) return null;const step_m=z64(sem,f_scope,ftok,ltok,mr,depth + 1) orelse return null;per_iter_sum=std.math.add(u128,per_iter_sum,step_m) catch return null;},else=>{},}}if (req_inc_ni!=null and !saw_req) return null;if (target_for_ni==0) return null;
// Verify target_for_ni is dominated by decl_blk_ni without outer loops or labeled switches
var fc:u32=target_for_ni;while (sem.parents[fc]!=0) : (fc=sem.parents[fc]) {const fp=sem.parents[fc];if (fp==decl_blk_ni) break;if (fp==f_scope.fn_node) return null;const fpn:Ast.Node.Index=@enumFromInt(fp);if (tree.fullSwitch(fpn)) |fsw| { if (fsw.label_token!=null) return null;}const fpt=tree.nodeTag(fpn);
if (fpt==.@"defer" or fpt==.@"errdefer" or fpt==.fn_decl or fpt==.@"while" or fpt==.while_simple or fpt==.while_cont or fpt==.@"for" or fpt==.for_simple) return null;
}const for_n:Ast.Node.Index=@enumFromInt(target_for_ni);if (va.decl_last_tok>=tree.firstToken(for_n)) return null;const ff=tree.fullFor(for_n) orelse return null;if (ff.inline_token!=null or ff.ast.inputs.len!=1 or ff.ast.else_expr!=.none) return null;if (z280(tree.firstToken(ff.ast.inputs[0]),tree.lastToken(ff.ast.inputs[0]),va.name,tree)) return null;const inp0=unwrapGrouped(tree,ff.ast.inputs[0]);if (tree.nodeTag(inp0)!=.for_range) return null;const r_lo,const r_hi_opt=tree.nodeData(inp0).node_and_opt_node;const r_hi=r_hi_opt.unwrap() orelse return null;if (!isNonNegLitNode(tree,unwrapGrouped(tree,r_lo))) return null;const lo_v=parseNonNegIntOrCharLit(trimSrc(tree,unwrapGrouped(tree,r_lo))) orelse return null;const hi_max=z64(sem,f_scope,tree.firstToken(for_n),tree.lastToken(r_hi),r_hi,depth + 1) orelse return null;const iters:u128=if (hi_max > lo_v) hi_max - lo_v else 0;const prod=std.math.mul(u128,iters,per_iter_sum) catch return null;const tot=std.math.add(u128,init_max,prod) catch return null;return if (tot<=max_p) tot else null;}fn z280(s:u32,e:u32,nm:[]const u8,tree:*const Ast) bool {return hasAnyIdentRefInTokenRange(tree,s,e,nm);}
fn z185(sem:*const SemanticIndex,inc_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(inc_node);if (tree.nodeTag(inc_node)!=.assign_add_wrap) return false;const f_scope=sem.enclosingFn(tree.firstToken(inc_node)) orelse return false;if (f_scope.is_generic) return false;const il,const ir=tree.nodeData(inc_node).node_and_node;const ilu=unwrapGrouped(tree,il);if (tree.nodeTag(ilu)!=.identifier) return false;const va=z256(sem,f_scope,ilu) orelse return false;if (va.is_param or va.is_const) return false;
// Check coupled while cont block `{ i += 1; j +%= S; }`
const out_ni=z247(tree,sem.parents,ni);const par=sem.parents[out_ni];if (par!=0 and z122(tree,@enumFromInt(par))) {const p2=sem.parents[par];if (p2!=0) {if (tree.fullWhile(@enumFromInt(p2))) |wh_c| {if (wh_c.ast.cont_expr.unwrap()) |ce_c| {if (@intFromEnum(ce_c)==par and z43(sem,f_scope,p2,wh_c,va)!=null) return true;}}}}
// Check bounded while-body increment: `i = K0; while ((i < K_hi) and ...) : (i += 1) { ... shift +%= K; }`
if (isNonNegLitNode(tree,unwrapGrouped(tree,ir))) {if (parseNonNegIntOrCharLit(trimSrc(tree,unwrapGrouped(tree,ir)))) |sk| {if (sk > 0 and z184(sem,f_scope,ni,va,sk)) return true;}}return z84(sem,f_scope,va,ni,0)!=null;}fn z184(sem:*const SemanticIndex,f_scope:FnScopeInfo,inc_ni:u32,va:ResolvedLocalUnsignedV46,step_k:u128) bool {const tree=sem.tree;if (z90(tree,va.name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;const max_p=z237(va.uty) orelse return false;if (va.decl_node==0 or va.init_node==0) return false;const init_v=z53(sem,@enumFromInt(va.init_node),0) orelse return false;const par=sem.parents[inc_ni];if (par==0 or !z122(tree,@enumFromInt(par))) return false;const wp=sem.parents[par];if (wp==0) return false;const wh_n:Ast.Node.Index=@enumFromInt(wp);const wh=tree.fullWhile(wh_n) orelse return false;if (wh.inline_token!=null or wh.payload_token!=null or wh.error_token!=null or wh.ast.else_expr!=.none) return false;if (@intFromEnum(wh.ast.then_expr)!=par) return false;if (va.decl_last_tok>=tree.firstToken(wh_n)) return false;if (countVarMutationsInSpanV44(tree,f_scope.body_first_tok,f_scope.body_last_tok,va.name)!=1) return false;
const decl_blk_wb=sem.parents[va.decl_node];if (decl_blk_wb==0 or !z122(tree,@enumFromInt(decl_blk_wb))) return false;{var wc:u32=wp;while (sem.parents[wc]!=0) : (wc=sem.parents[wc]) {const wpar=sem.parents[wc];if (wpar==decl_blk_wb) break;if (wpar==f_scope.fn_node) return false;const wpn:Ast.Node.Index=@enumFromInt(wpar);if (tree.fullSwitch(wpn)) |fsw| { if (fsw.label_token!=null) return false;}const wpt=tree.nodeTag(wpn);
if (wpt==.@"defer" or wpt==.@"errdefer" or wpt==.fn_decl or wpt==.@"while" or wpt==.while_simple or wpt==.while_cont or wpt==.@"for" or wpt==.for_simple) return false;
}}
// Bound iteration count either by `x >>= k` (`x: u64/u32` in `while (x >= C)`) or `i = 0; while ((i < Hi) ...) : (i += 1)`
if (wh.ast.cont_expr.unwrap()) |ce| {const ceu=unwrapGrouped(tree,ce);if (tree.nodeTag(ceu)==.assign_add or tree.nodeTag(ceu)==.assign_add_wrap) {const cl,const cr=tree.nodeData(ceu).node_and_node;if ((z53(sem,cr,0) orelse 0)==1) {if (z256(sem,f_scope,unwrapGrouped(tree,cl))) |vi| {if (countVarMutationsInSpanV44(tree,tree.firstToken(wh_n),tree.lastToken(wh_n),vi.name)==1) {if (z38(sem,f_scope,wh.ast.cond_expr,vi.name,vi.decl_first_tok,tree.firstToken(wh_n),tree.lastToken(wh_n),0)) |ub_i| {const blk_p=sem.parents[wp];if (blk_p!=0 and z122(tree,@enumFromInt(blk_p))) {var sb:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sb,@enumFromInt(blk_p))) |sts| {var init_i:?u128=null;for (sts) |st| {if (@intFromEnum(st)==wp) break;if (vi.decl_node==@intFromEnum(st) and vi.init_node!=0) init_i=z53(sem,@enumFromInt(vi.init_node),0)
else if (z269(sem,st,vi)) |li| init_i=li
else if (countVarMutationsInSpanV44(tree,tree.firstToken(st),tree.lastToken(st),vi.name)!=0) init_i=null;}if ((init_i orelse 1)==0) {const tot=std.math.add(u128,init_v,std.math.mul(u128,ub_i + 1,step_k) catch return false) catch return false;return tot<=max_p;}}}}}}}}} else {for (1..tree.nodes.len) |cidx| {const cn:Ast.Node.Index=@enumFromInt(cidx);
if (tree.firstToken(cn)>=tree.firstToken(wh.ast.then_expr) and tree.lastToken(cn)<=tree.lastToken(wh.ast.then_expr) and tree.nodeTag(cn)==.@"continue") return false;
}var sb:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sb,wh.ast.then_expr)) |bsts| {for (bsts) |bst| {const bsu=unwrapGrouped(tree,bst);if (tree.nodeTag(bsu)==.assign_shr) {const sl,const sr=tree.nodeData(bsu).node_and_node;if (z53(sem,sr,0)) |sh_k| {if (sh_k>=1) {if (z256(sem,f_scope,unwrapGrouped(tree,sl))) |vx| {if (!z90(tree,vx.name,f_scope.body_first_tok,f_scope.body_last_tok) and
countVarMutationsInSpanV44(tree,tree.firstToken(wh_n),tree.lastToken(wh_n),vx.name)==1 and
z28(sem,wh.ast.cond_expr,vx.name,vx.decl_first_tok,1,0)) {
const bw:u128=if (std.mem.eql(u8,vx.uty,"u8")) 8 else if (std.mem.eql(u8,vx.uty,"u16")) 16 else if (std.mem.eql(u8,vx.uty,"u32")) 32 else if (std.mem.eql(u8,vx.uty,"u64") or std.mem.eql(u8,vx.uty,"usize")) 64 else 128;
const tot=std.math.add(u128,init_v,std.math.mul(u128,bw,step_k) catch return false) catch return false;return tot<=max_p;}}}}}}}}return false;}fn z194(sem:*const SemanticIndex,dec_node:Ast.Node.Index) bool {const tree=sem.tree;if (tree.nodeTag(dec_node)!=.assign_sub_wrap) return false;const f_scope=sem.enclosingFn(tree.firstToken(dec_node)) orelse return false;if (f_scope.is_generic) return false;const dl,const dr=tree.nodeData(dec_node).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (tree.nodeTag(dlu)!=.identifier) return false;const va=z256(sem,f_scope,dlu) orelse return false;if (va.is_param or va.is_const) return false;if (tree.nodeTag(dru)==.div) {const sl,const sr=tree.nodeData(dru).node_and_node;if (z232(sem,unwrapGrouped(tree,sl),va.name,va.decl_first_tok) and z171(sem,sr)) {var sru=unwrapGrouped(tree,sr);var bc_d:[2]Ast.Node.Index=undefined;if (z283(tree,&bc_d,sru)) |bcd| {
if (std.mem.eql(u8,bcd.name,"@as") and bcd.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(tree,bcd.params[0])),va.uty)) {
sru=unwrapGrouped(tree,bcd.params[1]);}}if (z53(sem,sru,0)) |dv| { if (dv>=1) return true;}}return false;}if (!z171(sem,dru)) return false;if (tree.nodeTag(dru)==.shr) {const sl,const sr=tree.nodeData(dru).node_and_node;return z232(sem,unwrapGrouped(tree,sl),va.name,va.decl_first_tok) and z53(sem,sr,0)!=null;}return false;}fn z180(sem:*const SemanticIndex,mul_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(mul_node);if (tree.nodeTag(mul_node)!=.assign_mul_wrap) return false;const f_scope=sem.enclosingFn(tree.firstToken(mul_node)) orelse return false;if (f_scope.is_generic) return false;const ml,const mr=tree.nodeData(mul_node).node_and_node;const mlu=unwrapGrouped(tree,ml);const mru=unwrapGrouped(tree,mr);if (tree.nodeTag(mlu)!=.identifier or !isNonNegLitNode(tree,mru)) return false;const kv=parseNonNegIntOrCharLit(trimSrc(tree,mru)) orelse return false;if (kv==0 or kv==1) return true;const va=z256(sem,f_scope,mlu) orelse return false;if (va.is_param or va.is_const or z90(tree,va.name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;const max_p=z237(va.uty) orelse return false;const par=sem.parents[ni];
if (par==0 or !z122(tree,@enumFromInt(par))) return false;const wp=sem.parents[par];if (wp==0) return false;if (tree.fullWhile(@enumFromInt(wp))) |wh| {if (wh.inline_token==null and wh.payload_token==null and wh.error_token==null and wh.ast.else_expr==.none and
wh.ast.cont_expr==.none and @intFromEnum(wh.ast.then_expr)==par and
countVarMutationsInSpanV44(tree,tree.firstToken(@enumFromInt(wp)),tree.lastToken(@enumFromInt(wp)),va.name)==1) {if (z38(sem,f_scope,wh.ast.cond_expr,va.name,va.decl_first_tok,tree.firstToken(@enumFromInt(wp)),tree.lastToken(@enumFromInt(wp)),0)) |ub| {const prod=std.math.mul(u128,ub,kv) catch return false;return prod<=max_p;}}}return false;}fn z192(sem:*const SemanticIndex,bin_ni:u32,is_mul:bool) bool {const tree=sem.tree;if (z151(tree,sem.parents,bin_ni)) return false;const bin_node:Ast.Node.Index=@enumFromInt(bin_ni);const op_tok=tree.firstToken(bin_node);const op_last_tok=tree.lastToken(bin_node);const f_scope=sem.enclosingFn(op_tok) orelse return false;if (f_scope.is_generic) return false;const l_raw,const r_raw=tree.nodeData(bin_node).node_and_node;const lu=unwrapGrouped(tree,l_raw);const ru=unwrapGrouped(tree,r_raw);if (z148(tree,sem.parents,bin_ni)) return false;const uty=z105(sem,bin_ni,bin_node) orelse return false;if ((portableUnsignedRankV45(uty) orelse 0) < 3) return false;const max_p=z237(uty) orelse return false;if (!is_mul and z198(sem,f_scope,bin_ni,bin_node,uty,lu,ru)) return true;const out_ba47=z247(tree,sem.parents,bin_ni);const p_ba47=sem.parents[out_ba47];{
var b_as47:[2]Ast.Node.Index=undefined;const has_as_op47=(z283(tree,&b_as47,lu)!=null or z283(tree,&b_as47,ru)!=null);if (has_as_op47 and (!is_mul or (p_ba47!=0 and tree.nodeTag(@enumFromInt(p_ba47))==.bit_and))) return false;}var b_cp50:[2]Ast.Node.Index=undefined;const has_lit_op50=isNonNegLitNode(tree,lu) or isNonNegLitNode(tree,ru);if (!has_lit_op50) {if (z283(tree,&b_cp50,lu)!=null or z283(tree,&b_cp50,ru)!=null) return false;if (is_mul and tree.nodeTag(lu)==.bit_and and tree.nodeTag(ru)==.bit_and) return false;if (!is_mul and tree.nodeTag(lu)==.identifier and tree.nodeTag(ru)==.identifier and p_ba47!=0 and (tree.nodeTag(@enumFromInt(p_ba47))==.sub or tree.nodeTag(@enumFromInt(p_ba47))==.sub_wrap)) return false;const lty50=z106(sem,lu,0) orelse return false;const rty50=z106(sem,ru,0) orelse return false;if (!std.mem.eql(u8,lty50,uty) or !std.mem.eql(u8,rty50,uty)) return false;}if (!z171(sem,lu) or !z171(sem,ru)) return false;if (!is_mul) {if ((isNonNegLitNode(tree,lu) and (parseNonNegIntOrCharLit(trimSrc(tree,lu)) orelse 1)==0) or
(isNonNegLitNode(tree,ru) and (parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse 1)==0)){return exactStaticType(sem,bin_node,0)!=null;}} else {if ((isNonNegLitNode(tree,lu) and (parseNonNegIntOrCharLit(trimSrc(tree,lu)) orelse 2)<=1) or
(isNonNegLitNode(tree,ru) and (parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse 2)<=1)){return exactStaticType(sem,bin_node,0)!=null;}}const ml=z64(sem,f_scope,op_tok,op_last_tok,lu,0) orelse return false;const mr=z64(sem,f_scope,op_tok,op_last_tok,ru,0) orelse return false;if (ml > max_p or mr > max_p) return false;if (is_mul) {const prod=std.math.mul(u128,ml,mr) catch return false;return prod<=max_p;} else {const sum=std.math.add(u128,ml,mr) catch return false;return sum<=max_p;}}fn z33(sem:*const SemanticIndex,raw_cond:Ast.Node.Index,a_name:[]const u8,a_decl:u32,b_name:[]const u8,b_decl:u32,depth:usize) bool {if (depth > 12) return false;const tree=sem.tree;const u=unwrapGrouped(tree,raw_cond);const ctag=tree.nodeTag(u);if (ctag==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;return z33(sem,l,a_name,a_decl,b_name,b_decl,depth + 1) or
z33(sem,r,a_name,a_decl,b_name,b_decl,depth + 1);}switch (ctag) {.less_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;return z232(sem,unwrapGrouped(tree,l),a_name,a_decl) and z232(sem,unwrapGrouped(tree,r),b_name,b_decl);},.greater_or_equal=>{const l,const r=tree.nodeData(u).node_and_node;return z232(sem,unwrapGrouped(tree,l),b_name,b_decl) and z232(sem,unwrapGrouped(tree,r),a_name,a_decl);},else=>return false,}}fn z67(sem:*const SemanticIndex,f_scope:FnScopeInfo,use_tok:u32,use_last_tok:u32,raw_e:Ast.Node.Index,depth:usize) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_e);if (!z171(sem,u)) return null;if (isNonNegLitNode(tree,u)) return parseNonNegIntOrCharLit(trimSrc(tree,u));
if (tree.nodeTag(u)==.@"if" or tree.nodeTag(u)==.if_simple) {
const fif=tree.fullIf(u) orelse return null;if (fif.payload_token!=null or fif.error_token!=null) return null;const ee=fif.ast.else_expr.unwrap() orelse return null;const mt=z67(sem,f_scope,use_tok,use_last_tok,fif.ast.then_expr,depth + 1) orelse return null;var me_opt=z67(sem,f_scope,use_tok,use_last_tok,ee,depth + 1);const eu=unwrapGrouped(tree,ee);if (tree.nodeTag(eu)==.identifier) {if (z256(sem,f_scope,eu)) |va_e| {const cu=unwrapGrouped(tree,fif.ast.cond_expr);if (tree.nodeTag(cu)!=.bool_and and
countVarMutationsInSpanV44(tree,tree.firstToken(fif.ast.cond_expr),tree.lastToken(ee),va_e.name)==0){if (z36(sem,cu,va_e.name,va_e.decl_first_tok,1,0)) {me_opt=if (me_opt) |m0| @max(m0,1) else 1;}}}}const me=me_opt orelse return null;return @min(mt,me);}const ety=exactStaticType(sem,u,0) orelse return null;if ((portableUnsignedRankV45(ety) orelse 0)<3) return null;const max_u=z237(ety) orelse return null;switch (tree.nodeTag(u)) {.identifier=>{if (z53(sem,u,depth + 1)) |cv| return cv;const va=z256(sem,f_scope,u) orelse return null;if (va.is_const and !va.is_param and va.init_node!=0) {const in_s=tree.getNodeSource(@enumFromInt(va.init_node));
if (std.mem.indexOf(u8,in_s,"@min")==null and std.mem.indexOf(u8,in_s,"@max")==null) {
if (z67(sem,f_scope,va.decl_first_tok,va.decl_last_tok,@enumFromInt(va.init_node),depth + 1)) |mv_i| return mv_i;}}var anc:u32=@intFromEnum(u);var crossed_m=false;while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn,use_tok)) break;const ptg=tree.nodeTag(pn);
if (ptg==.@"defer" or ptg==.@"errdefer" or ptg==.fn_decl) break;
if (!crossed_m and z122(tree,pn) and tree.firstToken(pn)>=f_scope.body_first_tok and tree.lastToken(pn)<=f_scope.body_last_tok) {var sb:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sb,pn)) |sts| {var ti_o:?usize=null;for (sts,0..) |st,si| { if (@intFromEnum(st)==anc) { ti_o=si;break;}}if (ti_o) |ti| {const end_t=tree.lastToken(sts[ti]);for (sts[0..ti]) |st| {if (!va.is_param and va.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fd| {if (fd.ast.else_expr.unwrap()==null and z213(tree,fd.ast.then_expr) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,va.name)==0 and
z36(sem,fd.ast.cond_expr,va.name,va.decl_first_tok,1,0)) return 1;}}}}}
if (ptg==.@"for" or ptg==.for_simple or ptg==.@"while" or ptg==.while_simple or ptg==.while_cont) {
if (countVarMutationsInSpanV44(tree,tree.firstToken(pn),tree.lastToken(pn),va.name)!=0) crossed_m=true;}anc=par;}return null;},.bit_or=>{const l,const r=tree.nodeData(u).node_and_node;const ml=z67(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse 0;const mr=z67(sem,f_scope,use_tok,use_last_tok,r,depth + 1) orelse 0;return @max(ml,mr);},.add=>{const l,const r=tree.nodeData(u).node_and_node;const ml=z67(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse 0;const mr=z67(sem,f_scope,use_tok,use_last_tok,r,depth + 1) orelse 0;return std.math.add(u128,ml,mr) catch null;},.add_wrap=>{const l,const r=tree.nodeData(u).node_and_node;const max_l=z64(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse return null;const max_r=z64(sem,f_scope,use_tok,use_last_tok,r,depth + 1) orelse return null;const max_s=std.math.add(u128,max_l,max_r) catch return null;if (max_s > max_u) return null;const ml=z67(sem,f_scope,use_tok,use_last_tok,l,depth + 1) orelse 0;const mr=z67(sem,f_scope,use_tok,use_last_tok,r,depth + 1) orelse 0;return std.math.add(u128,ml,mr) catch null;},.sub=>{const l,const r=tree.nodeData(u).node_and_node;const va_s=z256(sem,f_scope,unwrapGrouped(tree,l)) orelse return null;
const vb_s=z256(sem,f_scope,unwrapGrouped(tree,r)) orelse return null;if (va_s.decl_first_tok==vb_s.decl_first_tok or !std.mem.eql(u8,va_s.uty,vb_s.uty)) return null;var anc:u32=@intFromEnum(u);while (sem.parents[anc]!=0) {const par=sem.parents[anc];if (par==f_scope.fn_node) break;const pn_p:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_p,use_tok)) break;const ptg=tree.nodeTag(pn_p);
if (ptg==.@"defer" or ptg==.@"errdefer" or ptg==.fn_decl or ptg==.@"for" or ptg==.for_simple or ptg==.@"while" or ptg==.while_simple or ptg==.while_cont) break;
if (z122(tree,pn_p) and tree.firstToken(pn_p)>=f_scope.body_first_tok and tree.lastToken(pn_p)<=f_scope.body_last_tok) {var sb:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&sb,pn_p)) |sts| {var tidx_o:?usize=null;for (sts,0..) |st,si| { if (@intFromEnum(st)==anc) { tidx_o=si;break;}}if (tidx_o) |ti| {const end_t=tree.lastToken(sts[ti]);for (sts[0..ti]) |st| {if (!va_s.is_param and va_s.decl_last_tok>=tree.firstToken(st)) continue;if (!vb_s.is_param and vb_s.decl_last_tok>=tree.firstToken(st)) continue;if (tree.fullIf(st)) |fd| {if (fd.ast.else_expr.unwrap()==null and z213(tree,fd.ast.then_expr) and
z33(sem,fd.ast.cond_expr,va_s.name,va_s.decl_first_tok,vb_s.name,vb_s.decl_first_tok,0) and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,va_s.name)==0 and
countVarMutationsInSpanV44(tree,tree.firstToken(st),end_t,vb_s.name)==0){return 1;}}}}}}anc=par;}return null;},else=>return null,}}fn z193(sem:*const SemanticIndex,sub_ni:u32) bool {const tree=sem.tree;if (z147(tree,sem.parents,sub_ni)) return false;const sub_node:Ast.Node.Index=@enumFromInt(sub_ni);if (tree.nodeTag(sub_node)!=.sub_wrap) return false;const sub_tok=tree.firstToken(sub_node);const sub_last_tok=tree.lastToken(sub_node);const f_scope=sem.enclosingFn(sub_tok) orelse return false;if (f_scope.is_generic) return false;const uty=exactStaticType(sem,sub_node,0) orelse return false;const max_p=z237(uty) orelse return false;const sl,const sr=tree.nodeData(sub_node).node_and_node;const lu=unwrapGrouped(tree,sl);const ru=unwrapGrouped(tree,sr);if (!z171(sem,lu) or !z171(sem,ru)) return false;if (isNonNegLitNode(tree,ru)) {const k_rhs=parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse return false;if (k_rhs==0) return true;if (k_rhs<=max_p and (portableUnsignedRankV45(uty) orelse 0)>=3 and tree.nodeTag(lu)!=.shl) {if (exactStaticType(sem,lu,0)) |lty| {if (std.mem.eql(u8,lty,uty)) {if (z67(sem,f_scope,sub_tok,sub_last_tok,lu,0)) |min_l| {if (min_l>=k_rhs) return true;}}}}}
if (isNonNegLitNode(tree,lu) and !isNonNegLitNode(tree,ru)) {const k_lhs=parseNonNegIntOrCharLit(trimSrc(tree,lu)) orelse return false;if (k_lhs==0 or k_lhs > max_p) return false;const rty=exactStaticType(sem,ru,0) orelse return false;if (!std.mem.eql(u8,rty,uty)) return false;const mr=z64(sem,f_scope,sub_tok,sub_last_tok,ru,0) orelse return false;return mr<=k_lhs;}return false;}fn z179(sem:*const SemanticIndex,inc_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(inc_node);if (tree.nodeTag(inc_node)!=.assign_add_wrap) return false;const inc_tok=tree.firstToken(inc_node);const inc_last_tok=tree.lastToken(inc_node);const f_scope=sem.enclosingFn(inc_tok) orelse return false;if (f_scope.is_generic) return false;const il,const ir=tree.nodeData(inc_node).node_and_node;const ilu=unwrapGrouped(tree,il);const iru=unwrapGrouped(tree,ir);if (tree.nodeTag(ilu)!=.identifier) return false;const va=z256(sem,f_scope,ilu) orelse return false;const step_k=z51(sem,iru,va.uty) orelse return false;if (step_k==0) return false;if (va.is_param or va.is_const) return false;const vd=tree.fullVarDecl(@enumFromInt(va.decl_node)) orelse return false;
if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return false;const max_p=z237(va.uty) orelse return false;if (step_k > max_p) return false;const va_rk49=portableUnsignedRankV45(va.uty) orelse return false;if (!isNonNegLitNode(tree,iru) and va_rk49<3) return false;const out_ni=z247(tree,sem.parents,ni);const par=sem.parents[out_ni];if (par==0) return false;var wh_ni:u32=0;if (tree.fullWhile(@enumFromInt(par))) |wh_d| {if (va_rk49<3) return false;const ce_d=wh_d.ast.cont_expr.unwrap() orelse return false;if (@intFromEnum(ce_d)!=out_ni) return false;const cond_s50=trimSrc(tree,wh_d.ast.cond_expr);
if (std.mem.eql(u8,trimSrc(tree,iru),"1") and std.mem.indexOfScalar(u8,cond_s50,')')==null and std.mem.indexOfScalar(u8,cond_s50,'<')!=null) return false;
wh_ni=par;} else if (z122(tree,@enumFromInt(par)) and tree.tokenTag(tree.firstToken(@enumFromInt(par)))==.l_brace) {const p2=sem.parents[par];if (p2!=0) {if (tree.fullWhile(@enumFromInt(p2))) |wh_b| {if (wh_b.ast.cont_expr.unwrap()) |ce_b| {if (@intFromEnum(ce_b)==par) {if (inc_last_tok < tree.lastToken(@enumFromInt(par)) and hasAnyIdentRefInTokenRange(tree,inc_last_tok + 1,tree.lastToken(@enumFromInt(par)),va.name)) return false;wh_ni=p2;}}}}}if (wh_ni==0) return false;const wh_node:Ast.Node.Index=@enumFromInt(wh_ni);const wh=tree.fullWhile(wh_node) orelse return false;if (wh.inline_token!=null or wh.payload_token!=null or wh.error_token!=null or wh.ast.else_expr!=.none) return false;if (countVarMutationsInSpanV44(tree,tree.firstToken(wh_node),tree.lastToken(wh_node),va.name)!=1) return false;if (step_k==1 and z102(sem,wh.ast.cond_expr,va.name,va.decl_first_tok,va.uty,tree.firstToken(wh_node),tree.lastToken(wh_node),0)) {return true;}if (z38(sem,f_scope,wh.ast.cond_expr,va.name,va.decl_first_tok,tree.firstToken(wh_node),tree.lastToken(wh_node),0)) |max_v| {return (std.math.add(u128,max_v,step_k) catch return false)<=max_p;}return false;}
fn z50(edits:[]const SpanEdit,s:usize,e:usize) bool {for (edits) |ed| {if (ed.start < e and s < ed.end) return true;}return false;}fn z182(sem:*const SemanticIndex,bin_ni:u32,is_mul:bool,cap_node:Ast.Node.Index,kv:u128,) bool {const tree=sem.tree;if (tree.nodeTag(cap_node)!=.identifier) return false;if (z150(tree,sem.parents,bin_ni)) return false;const f_scope=sem.enclosingFn(tree.firstToken(cap_node)) orelse return false;if (f_scope.is_generic) return false;const nm=tree.getNodeSource(cap_node);const ri=sem.resolveIdent(tree.firstToken(cap_node),nm) orelse return false;
if (ri.shadowed or ri.is_param or !ri.decl.is_const or ri.decl.is_for_elem_capture or !std.mem.eql(u8,ri.decl.ty_str,"usize")) return false;
const f_id=ri.decl.decl_node;if (f_id==0 or f_id>=tree.nodes.len) return false;const for_node:Ast.Node.Index=@enumFromInt(f_id);const ff=tree.fullFor(for_node) orelse return false;if (ff.inline_token!=null or ff.ast.inputs.len!=1) return false;const inp0=unwrapGrouped(tree,ff.ast.inputs[0]);if (tree.nodeTag(inp0)!=.for_range) return false;const r_lo,const r_hi_opt=tree.nodeData(inp0).node_and_opt_node;const r_hi=r_hi_opt.unwrap() orelse return false;const lo_u=unwrapGrouped(tree,r_lo);if (!isNonNegLitNode(tree,lo_u) or (parseNonNegIntOrCharLit(trimSrc(tree,lo_u)) orelse 1)!=0) return false;var loop_stmt:u32=f_id;const p_for=sem.parents[f_id];if (p_for!=0 and z122(tree,@enumFromInt(p_for)) and tree.tokenTag(tree.firstToken(@enumFromInt(p_for)))==.l_brace) {var wsbuf:[2]Ast.Node.Index=undefined;if (tree.blockStatements(&wsbuf,@enumFromInt(p_for))) |wstmts| {if (wstmts.len==1 and @intFromEnum(wstmts[0])==f_id) loop_stmt=p_for;}}const ub=z85(sem,f_scope,loop_stmt,r_hi);const hi=ub.hi_opt orelse return false;if (hi==0) return true;const max_i=hi - 1;const res=if (is_mul)
(std.math.mul(u128,max_i,kv) catch return false)
else
(std.math.add(u128,max_i,kv) catch return false);return res<=0xFFFF_FFFF;}fn z49(sem:*const SemanticIndex,use_node:Ast.Node.Index,f_scope:FnScopeInfo,ri:LocalDeclInfo,v_name:[]const u8,) ?[]const u8 {const tree=sem.tree;const decl_n:Ast.Node.Index=@enumFromInt(ri.decl_node);const vd=tree.fullVarDecl(decl_n) orelse return null;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return null;const init_n=vd.ast.init_node.unwrap() orelse return null;const init_u=unwrapGrouped(tree,init_n);if (!isNonNegLitNode(tree,init_u) or (parseNonNegIntOrCharLit(trimSrc(tree,init_u)) orelse 1)!=0) return null;const bn_id=sem.parents[ri.decl_node];if (bn_id==0) return null;const bn:Ast.Node.Index=@enumFromInt(bn_id);switch (tree.nodeTag(bn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{},else=>return null,}if (tree.firstToken(bn) < f_scope.body_first_tok or tree.lastToken(bn) > f_scope.body_last_tok) return null;var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,bn) orelse return null;var didx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==ri.decl_node) {didx_opt=idx;break;}}const didx=didx_opt orelse return null;
var use_child:u32=@intFromEnum(use_node);while (sem.parents[use_child]!=0 and sem.parents[use_child]!=bn_id) {use_child=sem.parents[use_child];}if (sem.parents[use_child]!=bn_id) return null;var tidx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==use_child) {tidx_opt=idx;break;}}const tidx=tidx_opt orelse return null;if (tidx<=didx) return null;const sole_inc=z74(tree,f_scope,v_name) orelse return null;const inc_tok=tree.firstToken(@enumFromInt(sole_inc));var anc:u32=sole_inc;while (sem.parents[anc]!=0 and sem.parents[anc]!=bn_id) {const par=sem.parents[anc];const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,inc_tok)) return null;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) return null;
if ((ptag==.@"while" or ptag==.@"for" or ptag==.while_simple or ptag==.while_cont or ptag==.for_simple) and sem.parents[par]!=bn_id) {
return null;}anc=par;}if (sem.parents[anc]!=bn_id) return null;var widx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {widx_opt=idx;break;}}const widx=widx_opt orelse return null;if (widx<=didx or widx>=tidx) return null;const wh_node:Ast.Node.Index=@enumFromInt(anc);const wh=tree.fullWhile(wh_node) orelse return null;if (wh.ast.else_expr!=.none or wh.payload_token!=null) return null;if (inc_tok>=tree.firstToken(wh.ast.cond_expr) and inc_tok<=tree.lastToken(wh.ast.cond_expr)) return null;var has_hi=false;var hi:u128=0;z16(sem,wh.ast.cond_expr,v_name,false,&has_hi,&hi,0);if (!has_hi) return null;
if (hi<=0xFF) return "u8";
if (hi<=0xFFFF) return "u16";
return null;}fn z181(sem:*const SemanticIndex,inc_node:Ast.Node.Index) bool {const tree=sem.tree;const ni:u32=@intFromEnum(inc_node);if (tree.nodeTag(inc_node)!=.assign_add_wrap) return false;if (!z196(tree,sem.parents[ni],ni,false)) return false;const f_scope=sem.enclosingFn(tree.firstToken(inc_node)) orelse return false;if (f_scope.is_generic) return false;const il,const ir=tree.nodeData(inc_node).node_and_node;const ilu=unwrapGrouped(tree,il);const iru=unwrapGrouped(tree,ir);if (tree.nodeTag(ilu)!=.identifier) return false;if (!isNonNegLitNode(tree,iru) or (parseNonNegIntOrCharLit(trimSrc(tree,iru)) orelse 0)!=1) return false;const v_name=tree.getNodeSource(ilu);const ri=sem.resolveIdent(tree.firstToken(ilu),v_name) orelse return false;if (ri.shadowed or ri.is_param or ri.decl.is_const or ri.decl.is_global_or_container) return false;const lty=sem.canonType(ri.decl.ty_str);
const max_p:u128=if (std.mem.eql(u8,lty,"u8"))
0xFF
else if (std.mem.eql(u8,lty,"u16"))
0xFFFF
else if (std.mem.eql(u8,lty,"u32") or std.mem.eql(u8,lty,"usize"))
0xFFFF_FFFF
else if (std.mem.eql(u8,lty,"u64"))
0xFFFF_FFFF_FFFF_FFFF
else if (std.mem.eql(u8,lty,"u128"))
std.math.maxInt(u128)
else
return false;if (z90(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;const decl_n:Ast.Node.Index=@enumFromInt(ri.decl.decl_node);const vd=tree.fullVarDecl(decl_n) orelse return false;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_var) return false;const init_n=vd.ast.init_node.unwrap() orelse return false;const init_u=unwrapGrouped(tree,init_n);if (!isNonNegLitNode(tree,init_u) or (parseNonNegIntOrCharLit(trimSrc(tree,init_u)) orelse 1)!=0) return false;const bn_id=sem.parents[ri.decl.decl_node];if (bn_id==0) return false;const bn:Ast.Node.Index=@enumFromInt(bn_id);switch (tree.nodeTag(bn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>{},else=>return false,}if (tree.firstToken(bn) < f_scope.body_first_tok or tree.lastToken(bn) > f_scope.body_last_tok) return false;var sbuf:[2]Ast.Node.Index=undefined;const stmts=tree.blockStatements(&sbuf,bn) orelse return false;var didx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==ri.decl.decl_node) {didx_opt=idx;break;}}const didx=didx_opt orelse return false;const sole_inc=z74(tree,f_scope,v_name) orelse return false;if (sole_inc!=ni) return false;const inc_tok=tree.firstToken(inc_node);
var anc:u32=sole_inc;while (sem.parents[anc]!=0 and sem.parents[anc]!=bn_id) {const par=sem.parents[anc];const pn_par:Ast.Node.Index=@enumFromInt(par);if (z154(tree,pn_par,inc_tok)) return false;const ptag=tree.nodeTag(pn_par);
if (ptag==.@"defer" or ptag==.@"errdefer" or ptag==.fn_decl) return false;
if ((ptag==.@"while" or ptag==.@"for" or ptag==.while_simple or ptag==.while_cont or ptag==.for_simple) and sem.parents[par]!=bn_id) {
return false;}anc=par;}if (sem.parents[anc]!=bn_id) return false;var widx_opt:?usize=null;for (stmts,0..) |st,idx| {if (@intFromEnum(st)==anc) {widx_opt=idx;break;}}const widx=widx_opt orelse return false;if (widx<=didx) return false;const wh_node:Ast.Node.Index=@enumFromInt(anc);const wh=tree.fullWhile(wh_node) orelse return false;if (wh.ast.cont_expr!=.none or wh.ast.else_expr!=.none or wh.payload_token!=null) return false;if (inc_tok>=tree.firstToken(wh.ast.cond_expr) and inc_tok<=tree.lastToken(wh.ast.cond_expr)) return false;if (tree.nodeTag(unwrapGrouped(tree,wh.ast.cond_expr))!=.bool_and) return false;var has_hi=false;var hi:u128=0;z16(sem,wh.ast.cond_expr,v_name,true,&has_hi,&hi,0);return has_hi and hi<=max_p;}fn z150(tree:*const Ast,parents:[]const u32,start_ni:u32) bool {var cur=parents[start_ni];var guard:usize=0;while (cur!=0 and guard < 64) :(guard += 1) {const pn:Ast.Node.Index=@enumFromInt(cur);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon,.fn_decl=>return false,.shl,.shl_sat,.shr,.builtin_call,.builtin_call_two,.builtin_call_comma,.builtin_call_two_comma=>return true,else=>{},}cur=parents[cur];}return false;}
fn z136(sem:*const SemanticIndex,n:Ast.Node.Index) bool {if (sem.enclosingFn(sem.tree.firstToken(n))) |fs| return fs.is_generic;return false;}fn z152(tree:*const Ast,parents:[]const u32,ni:u32) bool {var cur=ni;var steps:usize=0;while (steps < 24 and parents[cur]!=0) :(steps += 1) {const p=parents[cur];const pn:Ast.Node.Index=@enumFromInt(p);switch (tree.nodeTag(pn)) {.block,.block_semicolon,.block_two,.block_two_semicolon=>return false,.builtin_call,.builtin_call_comma,.builtin_call_two,.builtin_call_two_comma=>{var bb:[2]Ast.Node.Index=undefined;if (z283(tree,&bb,pn)) |bc_p| {
if (std.mem.eql(u8,bc_p.name,"@truncate")) return true;}
},else=>{},}cur=p;}return false;}fn checkShrWidthV41(w:u7,is_mul:bool,sv:u128,kv:u128) bool {if (sv < 1 or sv>=w) return false;const max_w:u128=(@as(u128,1) << w) - 1;if (kv > max_w) return false;const max_sh:u128=max_w >> @intCast(sv);const res=if (is_mul) (std.math.mul(u128,max_sh,kv) catch return false) else (std.math.add(u128,max_sh,kv) catch return false);return res<=max_w;}fn z78(uty:[]const u8,is_mul:bool,sv:u128,kv:u128) bool {
if (std.mem.eql(u8,uty,"u8")) return checkShrWidthV41(8,is_mul,sv,kv);
if (is_mul and std.mem.eql(u8,uty,"u16")) return checkShrWidthV41(16,true,sv,kv);
if (std.mem.eql(u8,uty,"u32")) return checkShrWidthV41(32,is_mul,sv,kv);
if (std.mem.eql(u8,uty,"u64")) return checkShrWidthV41(64,is_mul,sv,kv);
if (std.mem.eql(u8,uty,"usize")) return checkShrWidthV41(32,is_mul,sv,kv) and checkShrWidthV41(64,is_mul,sv,kv);
if (std.mem.eql(u8,uty,"u128")) {
if (sv < 1 or sv>=128) return false;const max_sh:u128=@as(u128,std.math.maxInt(u128)) >> @as(u7,@intCast(sv));_=if (is_mul) (std.math.mul(u128,max_sh,kv) catch return false) else (std.math.add(u128,max_sh,kv) catch return false);return true;}return false;}fn checkMaskWidthV41(w:u7,is_mul:bool,mv:u128,kv:u128) bool {const max_w:u128=(@as(u128,1) << w) - 1;if (mv > max_w or kv > max_w) return false;const res=if (is_mul) (std.math.mul(u128,mv,kv) catch return false) else (std.math.add(u128,mv,kv) catch return false);return res<=max_w;}fn z77(uty:[]const u8,is_mul:bool,mv:u128,kv:u128) bool {
if (std.mem.eql(u8,uty,"u32")) return checkMaskWidthV41(32,is_mul,mv,kv);
if (std.mem.eql(u8,uty,"u64")) return checkMaskWidthV41(64,is_mul,mv,kv);
if (std.mem.eql(u8,uty,"usize")) return checkMaskWidthV41(32,is_mul,mv,kv) and checkMaskWidthV41(64,is_mul,mv,kv);
if (std.mem.eql(u8,uty,"u128")) {
_=if (is_mul) (std.math.mul(u128,mv,kv) catch return false) else (std.math.add(u128,mv,kv) catch return false);return true;}return false;}fn z76(wty:[]const u8,nty:[]const u8,kv:u128) bool {
const max_n:u128=if (std.mem.eql(u8,nty,"u8"))
0xFF
else if (std.mem.eql(u8,nty,"u16"))
0xFFFF
else if (std.mem.eql(u8,nty,"u32"))
0xFFFF_FFFF
else
return false;
const max_p:u128=if (std.mem.eql(u8,wty,"u16"))
0xFFFF
else if (std.mem.eql(u8,wty,"u32") or std.mem.eql(u8,wty,"usize"))
0xFFFF_FFFF
else if (std.mem.eql(u8,wty,"u64"))
0xFFFF_FFFF_FFFF_FFFF
else if (std.mem.eql(u8,wty,"u128"))
std.math.maxInt(u128)
else
return false;if (max_n>=max_p or kv > max_p) return false;const prod=std.math.mul(u128,max_n,kv) catch return false;return prod<=max_p;}fn z132(sem:*const SemanticIndex,raw_ptr:Ast.Node.Index) ?bool {const raw_ty=exactStaticType(sem,unwrapGrouped(sem.tree,raw_ptr),0) orelse return null;
var s=std.mem.trim(u8,raw_ty," \t\r\n");
if (std.mem.indexOf(u8,s,"align(")!=null or std.mem.indexOf(u8,s,"volatile")!=null) return null;
if (std.mem.startsWith(u8,s,"?")) s=std.mem.trim(u8,s[1..]," \t\r\n");
if (std.mem.startsWith(u8,s,"[*]")) {
s=std.mem.trim(u8,s[3..]," \t\r\n");
} else if (std.mem.startsWith(u8,s,"*")) {
s=std.mem.trim(u8,s[1..]," \t\r\n");
} else return null;var is_const=false;
if (std.mem.startsWith(u8,s,"const ")) {
is_const=true;
s=std.mem.trim(u8,s[6..]," \t\r\n");}
const cty=sem.canonType(s);if (!sem.struct_types.contains(cty)) return null;return is_const;}fn z235(sem:*const SemanticIndex,raw_ty:[]const u8,depth:usize) ?u128 {if (depth > 4) return null;const tree=sem.tree;
const ty=sem.canonType(std.mem.trim(u8,raw_ty," \t\r\n"));
if (z80(sem,ty)) |sz| return sz;
if (ty.len>=4 and ty[0]=='[' and ty[1]!='*') {
const rb=std.mem.indexOfScalar(u8,ty,']') orelse return null;
const inside=ty[1..rb];
if (inside.len==0 or inside[0]=='*') return null;
const has_sent=std.mem.indexOfScalar(u8,inside,':')!=null;
const len_part=if (std.mem.indexOfScalar(u8,inside,':')) |ci| inside[0..ci] else inside;
const n_elem=parseNonNegIntOrCharLit(std.mem.trim(u8,len_part," \t")) orelse return null;
if (n_elem < 1 or n_elem > 0x0FFF_FFFF) return null;const elem_sz=z235(sem,ty[rb + 1 ..],depth + 1) orelse return null;return (n_elem + (if (has_sent) @as(u128,1) else 0)) * elem_sz;}if (sem.struct_types.contains(ty)) {for (tree.rootDecls()) |rd| {const vd=tree.fullVarDecl(rd) orelse continue;if (tree.tokenTag(vd.ast.mut_token)!=.keyword_const) continue;const ntok=vd.ast.mut_token + 1;if (tree.tokenTag(ntok)!=.identifier) continue;if (!std.mem.eql(u8,tree.tokenSlice(ntok),ty)) continue;const init_n=vd.ast.init_node.unwrap() orelse return null;var cbuf:[2]Ast.Node.Index=undefined;const cd=tree.fullContainerDecl(&cbuf,unwrapGrouped(tree,init_n)) orelse return null;if (tree.tokenTag(cd.ast.main_token)!=.keyword_struct) return null;var n_fields:usize=0;var sum_bytes:u128=0;for (cd.ast.members) |mem| {if (tree.fullContainerField(mem)) |cf| {if (cf.ast.tuple_like or cf.ast.align_expr.unwrap()!=null) return null;const fte=cf.ast.type_expr.unwrap() orelse return null;const f_sz=z235(sem,trimSrc(tree,fte),depth + 1) orelse return null;if (f_sz==0 or f_sz > 0x0FFF_FFFF) return null;sum_bytes += f_sz;n_fields += 1;} else if (tree.fullVarDecl(mem)!=null) {continue;} else {return null;}}
if (n_fields==0 or sum_bytes==0) return null;return sum_bytes * 2;}}return null;}fn z234(sem:*const SemanticIndex,raw_arg:Ast.Node.Index) ?u128 {const tree=sem.tree;const arg0=unwrapGrouped(tree,raw_arg);var b1:[2]Ast.Node.Index=undefined;if (z283(tree,&b1,arg0)) |bc1| {
if (!std.mem.eql(u8,bc1.name,"@TypeOf") or bc1.params.len!=1) return null;
const e0=unwrapGrouped(tree,bc1.params[0]);if (exactStaticType(sem,e0,0)) |ety| {if (z235(sem,ety,0)) |sz| return sz;}if (z107(sem,e0)) |isz| return isz;return null;}return z235(sem,trimSrc(tree,arg0),0);}fn z240(sem:*const SemanticIndex,raw_n:Ast.Node.Index) ?struct { min_b:u128,max_b:u128 } {const tree=sem.tree;const nu=unwrapGrouped(tree,raw_n);var b0:[2]Ast.Node.Index=undefined;var b1:[2]Ast.Node.Index=undefined;const bc0=z283(tree,&b0,nu) orelse return null;
if (!std.mem.eql(u8,bc0.name,"@sizeOf") or bc0.params.len!=1) return null;
const p0=unwrapGrouped(tree,bc0.params[0]);const raw_ty:[]const u8=if (z283(tree,&b1,p0)) |bc1| blk_ty:{
if (!std.mem.eql(u8,bc1.name,"@TypeOf") or bc1.params.len!=1) return null;
break :blk_ty exactStaticType(sem,unwrapGrouped(tree,bc1.params[0]),0) orelse return null;} else trimSrc(tree,p0);
const t=sem.canonType(std.mem.trim(u8,raw_ty," \t\r\n"));
if (std.mem.indexOf(u8,t,"[]")!=null) return null;
if (std.mem.startsWith(u8,t,"*") or std.mem.startsWith(u8,t,"?*") or
std.mem.startsWith(u8,t,"[*]") or std.mem.startsWith(u8,t,"?[*]") or
std.mem.startsWith(u8,t,"[*:0]") or std.mem.startsWith(u8,t,"?[*:0]") or
std.mem.eql(u8,t,"usize") or std.mem.eql(u8,t,"isize")){
return .{ .min_b=4,.max_b=8 };}
if (std.mem.eql(u8,t,"u8") or std.mem.eql(u8,t,"i8") or std.mem.eql(u8,t,"bool")) return .{ .min_b=1,.max_b=1 };
if (std.mem.eql(u8,t,"u16") or std.mem.eql(u8,t,"i16") or std.mem.eql(u8,t,"f16")) return .{ .min_b=2,.max_b=2 };
if (std.mem.eql(u8,t,"u32") or std.mem.eql(u8,t,"i32") or std.mem.eql(u8,t,"f32")) return .{ .min_b=4,.max_b=4 };
if (std.mem.eql(u8,t,"u64") or std.mem.eql(u8,t,"i64") or std.mem.eql(u8,t,"f64")) return .{ .min_b=8,.max_b=8 };
return null;}fn z214(sem:*const SemanticIndex,cmp_node:Ast.Node.Index,raw_rhs:Ast.Node.Index) bool {const tree=sem.tree;const ru=unwrapGrouped(tree,raw_rhs);if (tree.nodeTag(ru)!=.identifier) return false;const b_name=tree.getNodeSource(ru);const cmp_tok=tree.firstToken(cmp_node);const f_scope=sem.enclosingFn(cmp_tok) orelse return false;const rb=sem.resolveIdent(cmp_tok,b_name) orelse return false;if (rb.shadowed or rb.decl.is_global_or_container) return false;
if (!std.mem.eql(u8,sem.canonType(rb.decl.ty_str),"usize")) return false;
if (std.mem.indexOf(u8,rb.decl.ty_str,"volatile")!=null) return false;
if (z90(tree,b_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;if (!rb.decl.is_const and z89(tree,b_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;if (rb.decl.is_const and !rb.is_param and rb.decl.init_node!=0) {const init_u=unwrapGrouped(tree,@enumFromInt(rb.decl.init_node));if (tree.fullIf(init_u)) |fi| {if (fi.ast.else_expr.unwrap()) |else_n| {const cu=unwrapGrouped(tree,fi.ast.cond_expr);const tu=unwrapGrouped(tree,fi.ast.then_expr);const elu=unwrapGrouped(tree,else_n);const ctag=tree.nodeTag(cu);if (ctag==.greater_than or ctag==.greater_or_equal) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (isNonNegLitNode(tree,cru) and isNonNegLitNode(tree,tu) and
z173(sem,clu) and std.mem.eql(u8,trimSrc(tree,clu),trimSrc(tree,elu))){const kc=parseNonNegIntOrCharLit(trimSrc(tree,cru)) orelse 0x8000_0000;const kt=parseNonNegIntOrCharLit(trimSrc(tree,tu)) orelse 0x8000_0000;if (kc>=1 and kc<=0x7FFF_FFFF and kt>=1 and kt<=0x7FFF_FFFF and kt<=kc) return true;}} else if (ctag==.less_than or ctag==.less_or_equal) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (isNonNegLitNode(tree,cru) and isNonNegLitNode(tree,elu) and
z173(sem,clu) and std.mem.eql(u8,trimSrc(tree,clu),trimSrc(tree,tu))){const kc=parseNonNegIntOrCharLit(trimSrc(tree,cru)) orelse 0x8000_0000;const ke=parseNonNegIntOrCharLit(trimSrc(tree,elu)) orelse 0x8000_0000;if (kc>=1 and kc<=0x7FFF_FFFF and ke>=1 and ke<=0x7FFF_FFFF and kc<=ke) return true;}}}}}var cur_u=@intFromEnum(cmp_node);while (cur_u!=0) {const par_u=sem.parents[cur_u];if (par_u==0) break;const par_n:Ast.Node.Index=@enumFromInt(par_u);if (tree.firstToken(par_n) < f_scope.body_first_tok) break;const ptag=tree.nodeTag(par_n);if (ptag==.block or ptag==.block_semicolon or ptag==.block_two or ptag==.block_two_semicolon) {var sbuf:[2]Ast.Node.Index=undefined;const stmts=z10(tree,par_n,&sbuf);const cur_first=tree.firstToken(@enumFromInt(cur_u));for (stmts) |st| {if (@intFromEnum(st)==cur_u or tree.firstToken(st)>=cur_first) break;if (tree.firstToken(st)<=rb.decl.decl_last_tok) continue;const fi=tree.fullIf(st) orelse continue;if (fi.ast.else_expr.unwrap()!=null) continue;var then_n=unwrapGrouped(tree,fi.ast.then_expr);var tbuf:[2]Ast.Node.Index=undefined;const t_stmts=z10(tree,then_n,&tbuf);if (t_stmts.len==1) then_n=t_stmts[0];const th_tag=tree.nodeTag(then_n);
if (th_tag!=.@"return" and th_tag!=.@"break" and th_tag!=.@"continue") continue;
var disj:[16]Ast.Node.Index=undefined;var d_cnt:usize=0;z15(tree,fi.ast.cond_expr,&disj,&d_cnt);for (disj[0..d_cnt]) |dj| {const dju=unwrapGrouped(tree,dj);const dtag=tree.nodeTag(dju);if (dtag==.greater_than or dtag==.greater_or_equal) {const dl,const dr=tree.nodeData(dju).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (tree.nodeTag(dlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(dlu),b_name) and isNonNegLitNode(tree,dru)) {const kv=parseNonNegIntOrCharLit(trimSrc(tree,dru)) orelse continue;const max_ok:u128=if (dtag==.greater_than) 0x7FFF_FFFF else 0x8000_0000;if (kv>=1 and kv<=max_ok) return true;}} else if (dtag==.less_than or dtag==.less_or_equal) {const dl,const dr=tree.nodeData(dju).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (tree.nodeTag(dru)==.identifier and std.mem.eql(u8,tree.getNodeSource(dru),b_name) and isNonNegLitNode(tree,dlu)) {const kv=parseNonNegIntOrCharLit(trimSrc(tree,dlu)) orelse continue;const max_ok:u128=if (dtag==.less_than) 0x7FFF_FFFF else 0x8000_0000;if (kv>=1 and kv<=max_ok) return true;}}}}}cur_u=par_u;}return false;}
fn z225(sem:*const SemanticIndex,raw_n:Ast.Node.Index) ?Ast.Node.Index {const tree=sem.tree;const un0=unwrapGrouped(tree,raw_n);var b0:[2]Ast.Node.Index=undefined;var b1:[2]Ast.Node.Index=undefined;var b2:[2]Ast.Node.Index=undefined;const bc0=z283(tree,&b0,un0) orelse return null;
if (!std.mem.eql(u8,bc0.name,"@as") or bc0.params.len!=2) return null;
if (!std.mem.eql(u8,sem.canonType(trimSrc(tree,bc0.params[0])),"usize")) return null;
const bc1=z283(tree,&b1,unwrapGrouped(tree,bc0.params[1])) orelse return null;
if (!std.mem.eql(u8,bc1.name,"@bitCast") or bc1.params.len!=1) return null;
const bc2=z283(tree,&b2,unwrapGrouped(tree,bc1.params[0])) orelse return null;
if (!std.mem.eql(u8,bc2.name,"@as") or bc2.params.len!=2) return null;
if (!std.mem.eql(u8,sem.canonType(trimSrc(tree,bc2.params[0])),"isize")) return null;
return unwrapGrouped(tree,bc2.params[1]);}fn z123(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_e:Ast.Node.Index) bool {const tree=sem.tree;const eu=unwrapGrouped(tree,raw_e);const fi=tree.fullIf(eu) orelse return false;const else_n=fi.ast.else_expr.unwrap() orelse return false;const cu=unwrapGrouped(tree,fi.ast.cond_expr);const tu=unwrapGrouped(tree,fi.ast.then_expr);const elu=unwrapGrouped(tree,else_n);const ctag=tree.nodeTag(cu);if (ctag==.greater_than or ctag==.greater_or_equal) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (z202(sem,use_node,tu) and std.mem.eql(u8,tree.getNodeSource(tu),trimSrc(tree,clu)) and
isNonNegLitNode(tree,cru) and isNonNegLitNode(tree,elu)){const k0=parseNonNegIntOrCharLit(trimSrc(tree,cru)) orelse return false;const k1=parseNonNegIntOrCharLit(trimSrc(tree,elu)) orelse return false;return k0<=0x7FFF_FFFF and k1<=0x7FFF_FFFF;}} else if (ctag==.less_than or ctag==.less_or_equal) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (z202(sem,use_node,elu) and std.mem.eql(u8,tree.getNodeSource(elu),trimSrc(tree,clu)) and
isNonNegLitNode(tree,cru) and isNonNegLitNode(tree,tu)){const k0=parseNonNegIntOrCharLit(trimSrc(tree,cru)) orelse return false;const k1=parseNonNegIntOrCharLit(trimSrc(tree,tu)) orelse return false;return k0<=0x7FFF_FFFF and k1<=0x7FFF_FFFF;}}return false;}fn z252(sem:*const SemanticIndex,use_node:Ast.Node.Index,raw_n:Ast.Node.Index,depth:usize) ?[]const u8 {if (depth > 8) return null;if (exactStaticType(sem,raw_n,0)) |ty| return ty;const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);switch (tree.nodeTag(u)) {.identifier=>{const nm=tree.getNodeSource(u);const ri=sem.resolveIdent(tree.firstToken(use_node),nm) orelse return null;if (ri.shadowed or ri.is_param or ri.decl.is_global_or_container or ri.decl.ty_str.len!=0 or ri.decl.init_node==0) return null;if (z89(tree,nm,ri.decl.decl_last_tok,tree.lastToken(use_node))) return null;const init_u=unwrapGrouped(tree,@enumFromInt(ri.decl.init_node));return exactStaticType(sem,init_u,0);},.unwrap_optional=>{const opt_n,_=tree.nodeData(u).node_and_token;const opt_ty=z252(sem,use_node,opt_n,depth + 1) orelse return null;const pay=z73(opt_ty) orelse return null;return sem.canonType(pay);},.deref=>{const ptr_n=tree.nodeData(u).node;
const ptr_ty=z252(sem,use_node,ptr_n,depth + 1) orelse return null;const elem=z70(ptr_ty) orelse return null;return sem.canonType(elem);},.field_access=>{const lhs_n,const ftok=tree.nodeData(u).node_and_token;const fname=tree.tokenSlice(ftok);const lhs_ty_raw=z252(sem,use_node,lhs_n,depth + 1) orelse return null;
var sty=std.mem.trim(u8,lhs_ty_raw," \t\r\n");
if (std.mem.startsWith(u8,sty,"*const ")) {
sty=std.mem.trim(u8,sty[7..]," \t\r\n");
} else if (std.mem.startsWith(u8,sty,"*")) {
sty=std.mem.trim(u8,sty[1..]," \t\r\n");}
sty=sem.canonType(sty);var kbuf:[256]u8=undefined;
const key=std.fmt.bufPrint(&kbuf,"{s}.{s}",.{ sty,fname }) catch return null;
const fty=sem.struct_fields.get(key) orelse return null;if (fty.len==0) return null;return sem.canonType(fty);},else=>return null,}}fn hasConcreteFixedPeerOrAssignLhsV35(sem:*const SemanticIndex,peeled_nodes:[]const bool,out_ni:u32,want_ty:[]const u8,allow_cmp:bool,) bool {const tree=sem.tree;const p=sem.parents[out_ni];if (p==0) return false;const pm:Ast.Node.Index=@enumFromInt(p);const pt=tree.nodeTag(pm);const is_bw=(pt==.bit_and or pt==.bit_or or pt==.bit_xor);const is_cmp=allow_cmp and (pt==.equal_equal or pt==.bang_equal or pt==.less_than or pt==.less_or_equal or pt==.greater_than or pt==.greater_or_equal);if (is_bw or is_cmp) {const pl,const pr=tree.nodeData(pm).node_and_node;const peer=unwrapGrouped(tree,if (@intFromEnum(pl)==out_ni) pr else pl);if (peeled_nodes[@intFromEnum(peer)] or isAsBuiltinCallNode(tree,peer) or isDestInferredCastBuiltin(tree,peer) or z42(tree,peer)) return false;if (exactStaticType(sem,peer,0)) |pty| {return std.mem.eql(u8,pty,want_ty);}return false;}if (pt==.assign_bit_and or pt==.assign_bit_or or pt==.assign_bit_xor) {const pl,const pr=tree.nodeData(pm).node_and_node;if (@intFromEnum(pr)==out_ni) {
if (exactStaticType(sem,unwrapGrouped(tree,pl),0)) |lty| {return std.mem.eql(u8,lty,want_ty);}}}return false;}fn z11(sem:*const SemanticIndex,raw_br:Ast.Node.Index,want_ty:[]const u8,is_concrete_out:*bool) bool {const tree=sem.tree;const br=unwrapGrouped(tree,raw_br);if (isAsBuiltinCallNode(tree,br) or isDestInferredCastBuiltin(tree,br) or z42(tree,br)) return false;if (exactStaticType(sem,br,0)) |bty| {if (std.mem.eql(u8,bty,want_ty)) {is_concrete_out.*=true;return true;}}if (isNonNegLitNode(tree,br) and fitsNonNegComptimeIntInType(tree,br,want_ty)) {return true;}
if (want_ty.len > 0 and want_ty[0]=='i' and tree.nodeTag(br)==.negation) {
const nsub=unwrapGrouped(tree,tree.nodeData(br).node);if (isNonNegLitNode(tree,nsub) and (parseNonNegIntOrCharLit(trimSrc(tree,nsub)) orelse 2)==1) {return true;}}
if (tree.nodeTag(br)==.@"catch") {
const cl,const cr=tree.nodeData(br).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);var cbuf:[1]Ast.Node.Index=undefined;if (tree.fullCall(&cbuf,clu)) |fc| {const callee=unwrapGrouped(tree,fc.ast.fn_expr);var fsi_opt:?FnScopeInfo=null;if (tree.nodeTag(callee)==.identifier) {if (sem.unique_fns.get(tree.getNodeSource(callee))) |u_opt| fsi_opt=u_opt;} else if (tree.nodeTag(callee)==.field_access) {const lhs_n,const ftok=tree.nodeData(callee).node_and_token;if (tree.nodeTag(unwrapGrouped(tree,lhs_n))==.identifier) {var qbuf:[256]u8=undefined;
if (std.fmt.bufPrint(&qbuf,"{s}.{s}",.{ tree.getNodeSource(unwrapGrouped(tree,lhs_n)),tree.tokenSlice(ftok) })) |qk| {
fsi_opt=sem.qual_fns.get(qk);} else |_| {}}}if (fsi_opt) |fsi| {
if (!fsi.is_generic and std.mem.indexOfScalar(u8,fsi.ret_ty_str,'!')!=null and std.mem.eql(u8,sem.canonType(fsi.payload_ret_ty),want_ty)) {
const fb_ok=if (isNonNegLitNode(tree,cru) and fitsNonNegComptimeIntInType(tree,cru,want_ty))
true
else if (want_ty.len > 0 and want_ty[0]=='i' and tree.nodeTag(cru)==.negation) blk_neg:{
const nsub=unwrapGrouped(tree,tree.nodeData(cru).node);break :blk_neg isNonNegLitNode(tree,nsub) and (parseNonNegIntOrCharLit(trimSrc(tree,nsub)) orelse 2)==1;} else false;if (fb_ok) {is_concrete_out.*=true;return true;}}}}}return false;}fn isExactTypedIfExprMatchingReturnV35(sem:*const SemanticIndex,raw_inner:Ast.Node.Index,want_ty:[]const u8) bool {const tree=sem.tree;const in_u=unwrapGrouped(tree,raw_inner);const tag=tree.nodeTag(in_u);
if (tag!=.@"if" and tag!=.if_simple) return false;
const fi=tree.fullIf(in_u) orelse return false;const else_n=fi.ast.else_expr.unwrap() orelse return false;var c_then=false;var c_else=false;if (!z11(sem,fi.ast.then_expr,want_ty,&c_then)) return false;if (!z11(sem,else_n,want_ty,&c_else)) return false;return c_then or c_else;}fn z45(raw:[]const u8) ?usize {
if (raw.len < 2 or raw[0]!='"' or raw[raw.len - 1]!='"') return null;
var i:usize=1;const end:usize=raw.len - 1;var n:usize=0;while (i < end) {
if (raw[i]=='\\') {
if (i + 1>=end) return null;const esc=raw[i + 1];switch (esc) {
'n','r','t','\\','"','\'' => {
n += 1;i += 2;
}, 'x' => {
if (i + 3>=end) return null;n += 1;i += 4;},else=>return null,}} else {n += 1;i += 1;}}return n;}fn isSideEffectFreeNonVolatileArithV32(sem:*const SemanticIndex,raw_n:Ast.Node.Index) bool {const tree=sem.tree;const nf=tree.firstToken(raw_n);const nl=tree.lastToken(raw_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < nf or kl > nl) continue;switch (tree.nodeTag(kn)) {.identifier=>{const inm=tree.getNodeSource(kn);if (sem.resolveIdent(kf,inm)) |ri| {
if (std.mem.indexOf(u8,ri.decl.ty_str,"volatile")!=null) return false;}
},.number_literal,.char_literal,.grouped_expression,.unwrap_optional,.array_access,.field_access,.add_wrap,.sub_wrap,.mul_wrap,.div,.mod,.shl,.shr,.bit_and,.bit_or,.bit_xor,=> {},else=>return false,}}return true;}fn z128(sem:*const SemanticIndex,use_node:Ast.Node.Index,id_node:Ast.Node.Index) bool {const tree=sem.tree;const iu=unwrapGrouped(tree,id_node);if (tree.nodeTag(iu)!=.identifier) return false;const nm=tree.getNodeSource(iu);const ri=sem.resolveIdent(tree.firstToken(use_node),nm) orelse return false;if (ri.shadowed or ri.decl.is_global_or_container or !ri.decl.is_const) return false;
if (!std.mem.eql(u8,sem.canonType(ri.decl.ty_str),"i32")) return false;
for (1..tree.nodes.len) |idx| {const dn:Ast.Node.Index=@enumFromInt(idx);if (tree.fullVarDecl(dn)) |vd| {if (vd.ast.mut_token==ri.decl.decl_first_tok) {const in_n=unwrapGrouped(tree,vd.ast.init_node.unwrap() orelse return false);if (isAsBuiltinCallNode(tree,in_n) or isDestInferredCastBuiltin(tree,in_n) or z42(tree,in_n)) return false;if (exactStaticType(sem,in_n,0)) |ity| {
return std.mem.eql(u8,ity,"u8");}
return false;}}}return false;}fn z176(sem:*const SemanticIndex,raw_n:Ast.Node.Index) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);if (!z173(sem,u)) return false;if (isAsBuiltinCallNode(tree,u) or isDestInferredCastBuiltin(tree,u) or z42(tree,u)) return false;if (exactStaticType(sem,u,0)) |ty| {
return std.mem.eql(u8,ty,"u8");}
return false;}fn z87(alloc:Allocator,style_src:[]const u8,val:u128) ![]const u8 {
if (style_src.len==3 and style_src[0]=='\'' and style_src[2]=='\'' and val>=32 and val<=126 and val!='\'' and val!='\\') {
return try std.fmt.allocPrint(alloc,"'{c}'",.{@as(u8,@intCast(val))});}
return try std.fmt.allocPrint(alloc,"{d}",.{val});}
fn z218(tree:*const Ast,raw_n:Ast.Node.Index) bool {const u=unwrapGrouped(tree,raw_n);if (tree.nodeTag(u)!=.mul) return false;const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (isNonNegLitNode(tree,lu) and (parseNonNegIntOrCharLit(trimSrc(tree,lu)) orelse 1)==0) return true;if (isNonNegLitNode(tree,ru) and (parseNonNegIntOrCharLit(trimSrc(tree,ru)) orelse 1)==0) return true;return false;}fn z126(tree:*const Ast,sname:[]const u8) bool {if (sname.len==0) return false;for (1..tree.nodes.len) |idx| {const dn:Ast.Node.Index=@enumFromInt(idx);if (tree.fullVarDecl(dn)) |vd| {const ntok=vd.ast.mut_token + 1;if (tree.tokenTag(vd.ast.mut_token)==.keyword_const and tree.tokenTag(ntok)==.identifier and std.mem.eql(u8,tree.tokenSlice(ntok),sname)) {if (vd.ast.init_node.unwrap()) |in_n| {var cbuf:[2]Ast.Node.Index=undefined;if (tree.fullContainerDecl(&cbuf,unwrapGrouped(tree,in_n))) |cd| {return tree.tokenTag(cd.ast.main_token)==.keyword_struct;}}}}}return false;}const SimpleStructFieldV31=struct {base_ident:[]const u8,struct_name:[]const u8,field_name:[]const u8,};
fn z255(sem:*const SemanticIndex,raw_n:Ast.Node.Index) ?SimpleStructFieldV31 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);if (tree.nodeTag(u)!=.field_access) return null;const ftok=tree.lastToken(u);if (tree.tokenTag(ftok)!=.identifier) return null;const fname=tree.tokenSlice(ftok);var cur=unwrapGrouped(tree,tree.nodeData(u).node_and_token[0]);if (tree.nodeTag(cur)==.unwrap_optional) {cur=unwrapGrouped(tree,tree.nodeData(cur).node_and_token[0]);} else if (tree.nodeTag(cur)==.deref) {cur=unwrapGrouped(tree,tree.nodeData(cur).node);}if (tree.nodeTag(cur)!=.identifier) return null;const bname=tree.getNodeSource(cur);const ri=sem.resolveIdent(tree.firstToken(cur),bname) orelse return null;if (ri.shadowed or ri.decl.is_global_or_container or ri.decl.ty_str.len==0) return null;
if (std.mem.indexOf(u8,ri.decl.ty_str,"volatile")!=null) return null;
var sname=z68(sem.canonType(ri.decl.ty_str)) orelse return null;if (sem.type_aliases.get(sname)) |al| {if (z68(al)) |al_s| sname=al_s;}if (!z126(tree,sname)) return false_or_null:{ break :false_or_null null;};return .{ .base_ident=bname,.struct_name=sname,.field_name=fname };}fn z245(sem:*const SemanticIndex,op_raw:Ast.Node.Index,w_fa:SimpleStructFieldV31,) bool {const tree=sem.tree;const op=unwrapGrouped(tree,op_raw);if (tree.nodeTag(op)==.identifier) {const nm=tree.getNodeSource(op);if (sem.resolveIdent(tree.firstToken(op),nm)) |ri| {
return !ri.shadowed and !ri.decl.is_global_or_container and std.mem.indexOf(u8,ri.decl.ty_str,"volatile")==null;}
return false;}if (z255(sem,op)) |op_fa| {return std.mem.eql(u8,op_fa.struct_name,w_fa.struct_name) and
!std.mem.eql(u8,op_fa.field_name,w_fa.field_name);}return false;}fn z94(sem:*const SemanticIndex,au:Ast.Node.Index,bu:Ast.Node.Index,expr_a_src:[]const u8,expr_b_src:[]const u8,base_a:[]const u8,base_b:[]const u8,operand_may_alias:bool,scan_start_tok:Ast.TokenIndex,scan_end_tok:Ast.TokenIndex,skip_start_tok:Ast.TokenIndex,skip_end_tok:Ast.TokenIndex,direct_assign_node:?Ast.Node.Index,) bool {const tree=sem.tree;if (scan_start_tok > scan_end_tok) return false;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < scan_start_tok or kf > scan_end_tok) continue;if (skip_start_tok<=skip_end_tok and kf>=skip_start_tok and kl<=skip_end_tok) continue;if (direct_assign_node) |da| {if (kn==da) continue;}const ktag=tree.nodeTag(kn);switch (ktag) {.call,.call_comma,.call_one,.call_one_comma=>return true,.builtin_call,.builtin_call_comma,.builtin_call_two,.builtin_call_two_comma=>{const bname=tree.tokenSlice(tree.nodeMainToken(kn));if (z159(bname)) return true;},.address_of=>{if (operand_may_alias) return true;const sub=unwrapGrouped(tree,tree.nodeData(kn).node);const ss=trimSrc(tree,sub);
if (std.mem.eql(u8,ss,expr_a_src) or std.mem.eql(u8,ss,expr_b_src) or
std.mem.eql(u8,ss,base_a) or std.mem.eql(u8,ss,base_b)) return true;if (z62(tree,sub)) |bname| {if (std.mem.eql(u8,bname,base_a) or std.mem.eql(u8,bname,base_b)) return true;}},.assign,.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_shl,.assign_shl_sat,.assign_shr,.assign_bit_and,.assign_bit_or,.assign_bit_xor,=> {const alhs,_=tree.nodeData(kn).node_and_node;const alu=unwrapGrouped(tree,alhs);if (ktag==.assign) {if (z255(sem,alu)) |w_fa| {if (z245(sem,au,w_fa) and
z245(sem,bu,w_fa)){continue;}}}if (operand_may_alias and tree.nodeTag(alu)!=.identifier) return true;const ls=trimSrc(tree,alu);if (std.mem.eql(u8,ls,expr_a_src) or std.mem.eql(u8,ls,expr_b_src) or
std.mem.eql(u8,ls,base_a) or std.mem.eql(u8,ls,base_b)) return true;if (z62(tree,alu)) |lhs_base| {if (std.mem.eql(u8,lhs_base,base_a) or std.mem.eql(u8,lhs_base,base_b)) {return true;}}},else=>{},}}return false;}fn z265(tree:*const Ast,raw_stmt:Ast.Node.Index) bool {const u=unwrapGrouped(tree,raw_stmt);
if (tree.nodeTag(u)==.@"break") return true;
var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,u,&sbuf)) |stmts| {if (stmts.len > 0) return z265(tree,stmts[stmts.len - 1]);}return false;}fn z228(sem:*const SemanticIndex,raw_n:Ast.Node.Index,narrow_u:[]const u8,a_nm:[]const u8,b_nm:[]const u8) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_n);if (tree.nodeTag(u)==.sub) {const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);if (tree.nodeTag(lu)==.identifier and tree.nodeTag(ru)==.identifier and
std.mem.eql(u8,tree.getNodeSource(lu),a_nm) and std.mem.eql(u8,tree.getNodeSource(ru),b_nm)){return true;}if (z279(sem,l,narrow_u)) |la| {if (z279(sem,r,narrow_u)) |rb| {const lau=unwrapGrouped(tree,la);const rbu=unwrapGrouped(tree,rb);if (tree.nodeTag(lau)==.identifier and tree.nodeTag(rbu)==.identifier and
std.mem.eql(u8,tree.getNodeSource(lau),a_nm) and std.mem.eql(u8,tree.getNodeSource(rbu),b_nm)){return true;}}}}var b1:[2]Ast.Node.Index=undefined;if (z283(tree,&b1,u)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(tree,bc1.params[0])),"u32")) {
var b2:[2]Ast.Node.Index=undefined;if (z283(tree,&b2,unwrapGrouped(tree,bc1.params[1]))) |bc2| {
if (std.mem.eql(u8,bc2.name,"@bitCast") and bc2.params.len==1) {
return z228(sem,bc2.params[0],narrow_u,a_nm,b_nm);}}}
if (std.mem.eql(u8,bc1.name,"@bitCast") and bc1.params.len==1) {
var b2:[2]Ast.Node.Index=undefined;if (z283(tree,&b2,unwrapGrouped(tree,bc1.params[0]))) |bc2| {
const exp_i:[]const u8=if (std.mem.eql(u8,narrow_u,"u8")) "i8" else "i16";
if (std.mem.eql(u8,bc2.name,"@as") and bc2.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(tree,bc2.params[0])),exp_i)) {
var b3:[2]Ast.Node.Index=undefined;if (z283(tree,&b3,unwrapGrouped(tree,bc2.params[1]))) |bc3| {
if (std.mem.eql(u8,bc3.name,"@truncate") and bc3.params.len==1) {
return z228(sem,bc3.params[0],narrow_u,a_nm,b_nm);}}}}}}return false;}fn z96(tree:*const Ast,ident:[]const u8,start_tok:Ast.TokenIndex,end_tok:Ast.TokenIndex) bool {if (start_tok > end_tok) return false;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);if (kf < start_tok or kf > end_tok) continue;switch (tree.nodeTag(kn)) {.assign,.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_shl,.assign_shl_sat,.assign_shr,.assign_bit_and,.assign_bit_or,.assign_bit_xor,=> {const alhs,_=tree.nodeData(kn).node_and_node;if (z62(tree,unwrapGrouped(tree,alhs))) |b| {if (std.mem.eql(u8,b,ident)) return true;}},else=>{},}}return false;}fn z204(sem:*const SemanticIndex,use_node:Ast.Node.Index,a_node:Ast.Node.Index,b_node:Ast.Node.Index,narrow_u:[]const u8,) bool {const tree=sem.tree;
if (!(std.mem.eql(u8,narrow_u,"u8") or std.mem.eql(u8,narrow_u,"u16"))) return false;
const au=unwrapGrouped(tree,a_node);const bu=unwrapGrouped(tree,b_node);if (tree.nodeTag(au)!=.identifier or tree.nodeTag(bu)!=.identifier) return false;const hi_name=tree.getNodeSource(au);const b_name=tree.getNodeSource(bu);if (std.mem.eql(u8,hi_name,b_name)) return false;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return false;const r_hi=sem.resolveIdent(use_tok,hi_name) orelse return false;const r_b=sem.resolveIdent(use_tok,b_name) orelse return false;if (r_hi.shadowed or r_b.shadowed or r_hi.decl.is_global_or_container or r_b.decl.is_global_or_container) return false;if (r_hi.decl.is_const or !std.mem.eql(u8,sem.canonType(r_hi.decl.ty_str),narrow_u)) return false;if (!std.mem.eql(u8,sem.canonType(r_b.decl.ty_str),narrow_u)) return false;if (z90(tree,hi_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;var blk_node:?Ast.Node.Index=null;for (1..tree.nodes.len) |idx| {const bn:Ast.Node.Index=@enumFromInt(idx);var sbuf_find:[2]Ast.Node.Index=undefined;if (z69(tree,bn,&sbuf_find)) |stmts| {for (stmts) |st| {if (tree.fullVarDecl(st)) |vd| {if (vd.ast.mut_token==r_hi.decl.decl_first_tok) {blk_node=bn;break;}}}}
if (blk_node!=null) break;}const outer_blk=blk_node orelse return false;var sbuf_outer:[2]Ast.Node.Index=undefined;const ostmts=z69(tree,outer_blk,&sbuf_outer) orelse return false;
var lo_name:[]const u8="";
var lo_decl_st:?Ast.Node.Index=null;var hi_decl_st:?Ast.Node.Index=null;for (ostmts) |st| {if (tree.fullVarDecl(st)) |vd| {const ntok=vd.ast.mut_token + 1;if (tree.tokenTag(vd.ast.mut_token)==.keyword_var and tree.tokenTag(ntok)==.identifier) {const nm=tree.tokenSlice(ntok);if (std.mem.eql(u8,nm,hi_name)) hi_decl_st=st;}}}const hi_st=hi_decl_st orelse return false;const hi_vd=tree.fullVarDecl(hi_st).?;const hi_init=unwrapGrouped(tree,hi_vd.ast.init_node.unwrap() orelse return false);if (!z173(sem,hi_init)) return false;for (ostmts) |st| {if (st==hi_st) continue;if (tree.fullVarDecl(st)) |vd| {const ntok=vd.ast.mut_token + 1;if (tree.tokenTag(vd.ast.mut_token)==.keyword_var and tree.tokenTag(ntok)==.identifier) {const nm=tree.tokenSlice(ntok);if (!r_b.decl.is_const and !std.mem.eql(u8,nm,b_name)) continue;if (vd.ast.type_node.unwrap()) |tn| {if (!std.mem.eql(u8,sem.canonType(trimSrc(tree,tn)),narrow_u)) continue;} else continue;const lo_in=unwrapGrouped(tree,vd.ast.init_node.unwrap() orelse continue);if (!z173(sem,lo_in)) continue;if (z90(tree,nm,f_scope.body_first_tok,f_scope.body_last_tok)) continue;const decls_first=@min(tree.firstToken(st),tree.firstToken(hi_st));
const decls_last=@max(tree.lastToken(st),tree.lastToken(hi_st));var init_guarded=false;const hi_in_s=trimSrc(tree,hi_init);const lo_in_s=trimSrc(tree,lo_in);const base_hi_in=z62(tree,hi_init) orelse continue;const base_lo_in=z62(tree,lo_in) orelse continue;for (ostmts) |gst| {if (tree.lastToken(gst)>=decls_first) break;if (tree.fullIf(unwrapGrouped(tree,gst))) |gfi| {if (gfi.ast.else_expr==.none and z267(tree,gfi.ast.then_expr)) {const cf=tree.firstToken(gfi.ast.cond_expr);const ef=tree.firstToken(gfi.ast.then_expr);const el=tree.lastToken(gfi.ast.then_expr);if (z30(tree,gfi.ast.cond_expr,hi_in_s,lo_in_s) and
!z93(tree,hi_in_s,lo_in_s,base_hi_in,base_lo_in,true,cf,decls_last,ef,el,null)){init_guarded=true;break;}}}}if (init_guarded) {lo_name=nm;lo_decl_st=st;break;}}}}const lo_st=lo_decl_st orelse return false;const after_decls_tok=@max(tree.lastToken(lo_st),tree.lastToken(hi_st)) + 1;var loop_node_opt:?Ast.Node.Index=null;for (ostmts) |st| {if (tree.firstToken(st) < after_decls_tok) continue;const su=unwrapGrouped(tree,st);if (isLoopAstTag(tree.nodeTag(su))) {loop_node_opt=su;break;}var sb2:[2]Ast.Node.Index=undefined;if (z69(tree,su,&sb2)) |inner_s| {if (inner_s.len==1 and isLoopAstTag(tree.nodeTag(unwrapGrouped(tree,inner_s[0])))) {loop_node_opt=unwrapGrouped(tree,inner_s[0]);break;}}}const loop_n=loop_node_opt orelse return false;const loop_f=tree.firstToken(loop_n);const loop_l=tree.lastToken(loop_n);if (z96(tree,lo_name,after_decls_tok,loop_f - 1)) return false;if (z96(tree,hi_name,after_decls_tok,loop_f - 1)) return false;const lbody_raw:Ast.Node.Index=if (tree.fullFor(loop_n)) |ff| ff.ast.then_expr else return false;var sb_loop:[2]Ast.Node.Index=undefined;const lstmts=z69(tree,unwrapGrouped(tree,lbody_raw),&sb_loop) orelse return false;
var csz_name:[]const u8="";
var need_name:[]const u8="";
var k_need:u128=0;var brk_idx:?usize=null;var brk_cond_node:?Ast.Node.Index=null;for (lstmts,0..) |lst,li| {if (tree.fullVarDecl(lst)) |lvd| {const lntok=lvd.ast.mut_token + 1;if (tree.tokenTag(lvd.ast.mut_token)==.keyword_const and tree.tokenTag(lntok)==.identifier) {const lnm=tree.tokenSlice(lntok);if (lvd.ast.type_node.unwrap()) |ltn| {const lty=sem.canonType(trimSrc(tree,ltn));if (std.mem.eql(u8,lty,narrow_u) and csz_name.len==0) {csz_name=lnm;
} else if (std.mem.eql(u8,lty,"u32") and csz_name.len > 0) {
if (lvd.ast.init_node.unwrap()) |nin_raw| {const nin=unwrapGrouped(tree,nin_raw);if (tree.nodeTag(nin)==.add_wrap or tree.nodeTag(nin)==.add) {const nl,const nr=tree.nodeData(nin).node_and_node;const nlu=unwrapGrouped(tree,nl);const nru=unwrapGrouped(tree,nr);var b_nas:[2]Ast.Node.Index=undefined;if (isNonNegLitNode(tree,nru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,nru))) |kv| {if (kv>=1 and kv<=1024) {if (z283(tree,&b_nas,nlu)) |bc_nas| {
if (std.mem.eql(u8,bc_nas.name,"@as") and bc_nas.params.len==2 and
std.mem.eql(u8,sem.canonType(trimSrc(tree,bc_nas.params[0])),"u32")){
const c_in=unwrapGrouped(tree,bc_nas.params[1]);if (tree.nodeTag(c_in)==.identifier and std.mem.eql(u8,tree.getNodeSource(c_in),csz_name)) {need_name=lnm;k_need=kv;}}}}}}}}}}}}if (need_name.len > 0) {if (tree.fullIf(unwrapGrouped(tree,lst))) |lfi| {if (lfi.ast.else_expr==.none and z265(tree,lfi.ast.then_expr)) {const lc=unwrapGrouped(tree,lfi.ast.cond_expr);if (tree.nodeTag(lc)==.less_than) {const cl,const cr=tree.nodeData(lc).node_and_node;const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(cru)==.identifier and std.mem.eql(u8,tree.getNodeSource(cru),need_name) and
z228(sem,cl,narrow_u,hi_name,lo_name)){brk_idx=li;brk_cond_node=lc;break;}}}}}}const b_i=brk_idx orelse return false;const brk_last_tok=tree.lastToken(lstmts[b_i]);if (z96(tree,lo_name,loop_f,brk_last_tok)) return false;if (z96(tree,hi_name,loop_f,brk_last_tok)) return false;var lo_step_ok=false;var hi_step_stmt:?Ast.Node.Index=null;for (lstmts[b_i + 1 ..]) |astmt| {const au_s=unwrapGrouped(tree,astmt);if (tree.nodeTag(au_s)==.assign) {const al,const ar=tree.nodeData(au_s).node_and_node;const alu=unwrapGrouped(tree,al);const aru=unwrapGrouped(tree,ar);if (tree.nodeTag(alu)==.identifier and std.mem.eql(u8,tree.getNodeSource(alu),lo_name)) {if (lo_step_ok) return false;if (tree.nodeTag(aru)==.add_wrap or tree.nodeTag(aru)==.add) {const ll,const lr=tree.nodeData(aru).node_and_node;const llu=unwrapGrouped(tree,ll);const lru=unwrapGrouped(tree,lr);if (tree.nodeTag(llu)==.identifier and std.mem.eql(u8,tree.getNodeSource(llu),lo_name) and isNonNegLitNode(tree,lru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,lru))) |k_lo| {if (k_lo<=k_need) lo_step_ok=true else return false;} else return false;} else return false;} else return false;continue;}
if (tree.nodeTag(alu)==.identifier and std.mem.eql(u8,tree.getNodeSource(alu),hi_name)) {if (hi_step_stmt!=null) return false;if (z228(sem,aru,narrow_u,hi_name,csz_name)) {hi_step_stmt=au_s;continue;}return false;}}if (z96(tree,lo_name,tree.firstToken(au_s),tree.lastToken(au_s))) return false;if (z96(tree,hi_name,tree.firstToken(au_s),tree.lastToken(au_s))) return false;}if (!lo_step_ok or hi_step_stmt==null) return false;if (std.mem.eql(u8,b_name,lo_name)) {const bc_n=brk_cond_node.?;if (use_tok>=tree.firstToken(bc_n) and use_tok<=tree.lastToken(bc_n)) return true;if (use_tok > loop_l and
!z96(tree,lo_name,loop_l + 1,use_tok) and
!z96(tree,hi_name,loop_l + 1,use_tok)){return true;}} else if (std.mem.eql(u8,b_name,csz_name)) {const hs=hi_step_stmt.?;if (use_tok>=tree.firstToken(hs) and use_tok<=tree.lastToken(hs)) return true;}return false;}fn z61(sem:*const SemanticIndex,expr_ni:u32) ?[]const u8 {if (z59(sem,expr_ni)) |ty| return ty;const tree=sem.tree;const outer=z247(tree,sem.parents,expr_ni);const p=sem.parents[outer];if (p==0) return null;if (tree.fullIf(@enumFromInt(p))) |fi| {if (@intFromEnum(fi.ast.then_expr)==outer or
(fi.ast.else_expr.unwrap()!=null and @intFromEnum(fi.ast.else_expr.unwrap().?)==outer)){return z61(sem,p);}}return null;}fn z220(sem:*const SemanticIndex,raw_bc_node:Ast.Node.Index) ?u64 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_bc_node);var b1:[2]Ast.Node.Index=undefined;const bc1=z283(tree,&b1,u) orelse return null;
if (!std.mem.eql(u8,bc1.name,"@bitCast") or bc1.params.len!=1) return null;
const in1=unwrapGrouped(tree,bc1.params[0]);var b2:[2]Ast.Node.Index=undefined;const bc2=z283(tree,&b2,in1) orelse return null;
if (!std.mem.eql(u8,bc2.name,"@as") or bc2.params.len!=2) return null;
if (!std.mem.eql(u8,sem.canonType(trimSrc(tree,bc2.params[0])),"isize")) return null;
const neg_n=unwrapGrouped(tree,bc2.params[1]);if (tree.nodeTag(neg_n)!=.negation) return null;const lit_n=unwrapGrouped(tree,tree.nodeData(neg_n).node);if (!isNonNegLitNode(tree,lit_n)) return null;const lv=parseNonNegIntOrCharLit(trimSrc(tree,lit_n)) orelse return null;if (lv < 1 or lv > 0x8000_0000) return null;return @intCast(lv - 1);}fn z155(sem:*const SemanticIndex,use_node:Ast.Node.Index,id_node:Ast.Node.Index) bool {const tree=sem.tree;const iu=unwrapGrouped(tree,id_node);if (tree.nodeTag(iu)!=.identifier) return false;const nm=tree.getNodeSource(iu);const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return false;const ri=sem.resolveIdent(use_tok,nm) orelse return false;if (ri.shadowed or ri.decl.is_global_or_container or ri.decl.is_const) return false;
if (!std.mem.eql(u8,sem.canonType(ri.decl.ty_str),"usize")) return false;
if (z90(tree,nm,f_scope.body_first_tok,f_scope.body_last_tok)) return false;const init_v=parseNonNegIntOrCharLit(ri.decl.init_str) orelse return false;if (init_v < 1 or init_v > 64) return false;var p=sem.parents[@intFromEnum(use_node)];var wnode_opt:?Ast.Node.Index=null;while (p!=0) :(p=sem.parents[p]) {const pn:Ast.Node.Index=@enumFromInt(p);if (tree.fullWhile(pn)) |fw| {if (fw.ast.cont_expr==.none) {const wc=unwrapGrouped(tree,fw.ast.cond_expr);if (tree.nodeTag(wc)==.greater_than) {const wl,const wr=tree.nodeData(wc).node_and_node;const wlu=unwrapGrouped(tree,wl);const wru=unwrapGrouped(tree,wr);if (tree.nodeTag(wlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(wlu),nm) and
isNonNegLitNode(tree,wru) and (parseNonNegIntOrCharLit(trimSrc(tree,wru)) orelse 99)==0){wnode_opt=pn;break;}}}}}const wnode=wnode_opt orelse return false;const fw=tree.fullWhile(wnode).?;var sb_w:[2]Ast.Node.Index=undefined;const wstmts=z69(tree,unwrapGrouped(tree,fw.ast.then_expr),&sb_w) orelse return false;if (wstmts.len < 2) return false;const dec_st=unwrapGrouped(tree,wstmts[0]);if (!(tree.nodeTag(dec_st)==.assign_sub_wrap or tree.nodeTag(dec_st)==.assign_sub)) return false;const dl,const dr=tree.nodeData(dec_st).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (!(tree.nodeTag(dlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(dlu),nm) and
isNonNegLitNode(tree,dru) and (parseNonNegIntOrCharLit(trimSrc(tree,dru)) orelse 0)==1)){return false;}if (use_tok<=tree.lastToken(dec_st)) return false;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);if (kf < f_scope.body_first_tok or kf > f_scope.body_last_tok) continue;if (kn==dec_st) continue;switch (tree.nodeTag(kn)) {.assign,.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_shl,.assign_shl_sat,.assign_shr,.assign_bit_and,.assign_bit_or,.assign_bit_xor,=> {const al,_=tree.nodeData(kn).node_and_node;if (z62(tree,unwrapGrouped(tree,al))) |b| {if (std.mem.eql(u8,b,nm)) return false;}},else=>{},}}return true;}fn z130(sem:*const SemanticIndex,use_node:Ast.Node.Index,id_node:Ast.Node.Index) bool {const tree=sem.tree;const iu=unwrapGrouped(tree,id_node);if (tree.nodeTag(iu)!=.identifier) return false;const nm=tree.getNodeSource(iu);const ri=sem.resolveIdent(tree.firstToken(use_node),nm) orelse return false;if (ri.shadowed or ri.decl.is_global_or_container or !ri.decl.is_const) return false;
if (!std.mem.eql(u8,sem.canonType(ri.decl.ty_str),"usize")) return false;
for (1..tree.nodes.len) |idx| {const dn:Ast.Node.Index=@enumFromInt(idx);if (tree.fullVarDecl(dn)) |vd| {if (vd.ast.mut_token==ri.decl.decl_first_tok) {const in_n=unwrapGrouped(tree,vd.ast.init_node.unwrap() orelse return false);if (tree.fullIf(in_n)) |fi| {const else_n=fi.ast.else_expr.unwrap() orelse return false;const cond_u=unwrapGrouped(tree,fi.ast.cond_expr);const tu=unwrapGrouped(tree,fi.ast.then_expr);const eu=unwrapGrouped(tree,else_n);const ctag=tree.nodeTag(cond_u);if ((ctag==.greater_than or ctag==.greater_or_equal) and isNonNegLitNode(tree,tu) and tree.nodeTag(eu)==.identifier) {const cl,const cr=tree.nodeData(cond_u).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(clu)==.identifier and std.mem.eql(u8,tree.getNodeSource(clu),tree.getNodeSource(eu)) and isNonNegLitNode(tree,cru)) {const lim1=parseNonNegIntOrCharLit(trimSrc(tree,tu)) orelse return false;const lim2=parseNonNegIntOrCharLit(trimSrc(tree,cru)) orelse return false;return lim1<=0x7FFF_FFFF and lim2<=0x7FFF_FFFF;}}}return false;}}}return false;}fn z129(sem:*const SemanticIndex,use_node:Ast.Node.Index,id_node:Ast.Node.Index,max_allowed:u128) bool {
const tree=sem.tree;const iu=unwrapGrouped(tree,id_node);if (tree.nodeTag(iu)!=.identifier) return false;const nm=tree.getNodeSource(iu);const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return false;const ri=sem.resolveIdent(use_tok,nm) orelse return false;if (ri.shadowed or ri.decl.is_global_or_container or !ri.decl.is_const) return false;for (1..tree.nodes.len) |idx| {const dn:Ast.Node.Index=@enumFromInt(idx);if (tree.fullVarDecl(dn)) |vd| {if (vd.ast.mut_token==ri.decl.decl_first_tok) {const in_n=unwrapGrouped(tree,vd.ast.init_node.unwrap() orelse return false);if (tree.fullIf(in_n)) |fi| {const else_n=fi.ast.else_expr.unwrap() orelse return false;const tu=unwrapGrouped(tree,fi.ast.then_expr);const eu=unwrapGrouped(tree,else_n);if (isNonNegLitNode(tree,tu) and tree.nodeTag(eu)==.bit_and) {const lv_t=parseNonNegIntOrCharLit(trimSrc(tree,tu)) orelse return false;const al,const ar=tree.nodeData(eu).node_and_node;_=al;const aru=unwrapGrouped(tree,ar);if (isNonNegLitNode(tree,aru)) {const mv_e=parseNonNegIntOrCharLit(trimSrc(tree,aru)) orelse return false;return lv_t<=max_allowed and mv_e<=max_allowed;}}}
if (tree.nodeTag(in_n)==.sub_wrap and max_allowed>=254 and std.mem.eql(u8,sem.canonType(ri.decl.ty_str),"u8")) {
const sl,const sr=tree.nodeData(in_n).node_and_node;const slu=unwrapGrouped(tree,sl);const sru=unwrapGrouped(tree,sr);if (tree.nodeTag(slu)==.identifier and isNonNegLitNode(tree,sru) and (parseNonNegIntOrCharLit(trimSrc(tree,sru)) orelse 0)==1) {const rem_nm=tree.getNodeSource(slu);const r_rem=sem.resolveIdent(tree.firstToken(dn),rem_nm) orelse return false;
if (!r_rem.shadowed and !r_rem.decl.is_global_or_container and std.mem.eql(u8,sem.canonType(r_rem.decl.ty_str),"u8") and
!z90(tree,rem_nm,f_scope.body_first_tok,f_scope.body_last_tok)){var pw=sem.parents[@intFromEnum(dn)];while (pw!=0) :(pw=sem.parents[pw]) {const pwn:Ast.Node.Index=@enumFromInt(pw);if (tree.fullWhile(pwn)) |fw| {const wc=unwrapGrouped(tree,fw.ast.cond_expr);if (tree.nodeTag(wc)==.greater_than) {const wl,const wr=tree.nodeData(wc).node_and_node;const wlu=unwrapGrouped(tree,wl);const wru=unwrapGrouped(tree,wr);if (tree.nodeTag(wlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(wlu),rem_nm) and
isNonNegLitNode(tree,wru) and (parseNonNegIntOrCharLit(trimSrc(tree,wru)) orelse 99)==0){const body_f=tree.firstToken(fw.ast.then_expr);if (!z96(tree,rem_nm,body_f,tree.firstToken(dn))) {return true;}}}}}}}}return false;}}}return false;}fn z160(ty:[]const u8) bool {
return std.mem.eql(u8,ty,"u8") or std.mem.eql(u8,ty,"u16");}
fn z274(alloc:Allocator,sem:*const SemanticIndex,raw_add:Ast.Node.Index) !?[]const u8 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_add);if (tree.nodeTag(u)!=.add) return null;const l,const r=tree.nodeData(u).node_and_node;const lu=unwrapGrouped(tree,l);const ru=unwrapGrouped(tree,r);var bl:[2]Ast.Node.Index=undefined;var br:[2]Ast.Node.Index=undefined;if (z283(tree,&bl,lu)) |bcl| {
if (std.mem.eql(u8,bcl.name,"@as") and bcl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(tree,bcl.params[0])),"i32")) {
const a_in=unwrapGrouped(tree,bcl.params[1]);if (!isDestInferredCastBuiltin(tree,a_in) and !z42(tree,a_in)) {if (exactStaticType(sem,a_in,0)) |aty| {if (z160(aty)) {if (z283(tree,&br,ru)) |bcr| {
if (std.mem.eql(u8,bcr.name,"@as") and bcr.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(tree,bcr.params[0])),"i32")) {
const b_in=unwrapGrouped(tree,bcr.params[1]);if (!isAsBuiltinCallNode(tree,b_in) and !isDestInferredCastBuiltin(tree,b_in) and !z42(tree,b_in)) {if (exactStaticType(sem,b_in,0)) |bty| {if (z160(bty)) {const as_a=try safeExprStr(alloc,tree,a_in);const bs_b=try safeExprStr(alloc,tree,b_in);
return try std.fmt.allocPrint(alloc,"@as(u32, {s}) + {s}",.{ as_a,bs_b });}}}}}
if (!isDestInferredCastBuiltin(tree,ru) and !z42(tree,ru)) {if (exactStaticType(sem,ru,0)) |rty| {if (z160(rty)) {const as_a=try safeExprStr(alloc,tree,a_in);const rs_r=try safeExprStr(alloc,tree,ru);
return try std.fmt.allocPrint(alloc,"@as(u32, {s}) + {s}",.{ as_a,rs_r });}}}}}}}}
if (!isDestInferredCastBuiltin(tree,lu) and !z42(tree,lu) and tree.nodeTag(ru)==.shr) {if (exactStaticType(sem,lu,0)) |lty| {if (z160(lty)) {const shl_n,const shr_n=tree.nodeData(ru).node_and_node;const shlu=unwrapGrouped(tree,shl_n);const shru=unwrapGrouped(tree,shr_n);if (isNonNegLitNode(tree,shru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,shru))) |kv| {if (kv>=1 and kv < 16) {if (z283(tree,&br,shlu)) |bcr| {
if (std.mem.eql(u8,bcr.name,"@as") and bcr.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(tree,bcr.params[0])),"i32")) {
const b_in=unwrapGrouped(tree,bcr.params[1]);if (!isAsBuiltinCallNode(tree,b_in) and !isDestInferredCastBuiltin(tree,b_in) and !z42(tree,b_in)) {if (exactStaticType(sem,b_in,0)) |bty| {if (z160(bty)) {const ls_l=try safeExprStr(alloc,tree,lu);const bs_b=try safeExprStr(alloc,tree,b_in);
return try std.fmt.allocPrint(alloc,"@as(u32, {s}) + ({s} >> {s})",.{ ls_l,bs_b,trimSrc(tree,shru) });}}}}}}}}}}}
return null;}fn z134(tree:*const Ast,raw_n:Ast.Node.Index,ident:[]const u8) bool {if (tree.nodeTag(raw_n)!=.assign) return false;const al,const ar=tree.nodeData(raw_n).node_and_node;const alu=unwrapGrouped(tree,al);const aru=unwrapGrouped(tree,ar);
if (tree.nodeTag(alu)!=.identifier or !std.mem.eql(u8,tree.getNodeSource(alu),"_")) return false;
if (tree.nodeTag(aru)!=.address_of) return false;const sub=unwrapGrouped(tree,tree.nodeData(aru).node);return tree.nodeTag(sub)==.identifier and std.mem.eql(u8,tree.getNodeSource(sub),ident);}fn z149(tree:*const Ast,parents:[]const u32,start_ni:u32,f_scope:FnScopeInfo) bool {var p=parents[start_ni];while (p!=0) :(p=parents[p]) {const pn:Ast.Node.Index=@enumFromInt(p);if (tree.firstToken(pn) < f_scope.body_first_tok) break;var cbuf:[2]Ast.Node.Index=undefined;if (tree.fullContainerDecl(&cbuf,pn)!=null) return true;}return false;}fn z135(sem:*const SemanticIndex,bin_ni:u32,tag:Ast.Node.Tag,wide_ty:[]const u8,) bool {
if (std.mem.eql(u8,wide_ty,"u64") or std.mem.eql(u8,wide_ty,"i64")) return true;
if (std.mem.eql(u8,wide_ty,"u32") and tag==.add_wrap) return true;
if (std.mem.eql(u8,wide_ty,"usize") and tag==.mul_wrap) return true;
if (std.mem.eql(u8,wide_ty,"i32") and tag==.sub) {
if (z137(sem,bin_ni)) return true;if (z60(sem,bin_ni)) |s| {
return s.kind!=.outer_as_branch and std.mem.eql(u8,s.ty,"i32");}}
return false;}fn z59(sem:*const SemanticIndex,expr_ni:u32) ?[]const u8 {if (z60(sem,expr_ni)) |s| {if (s.kind!=.outer_as_branch) return s.ty;}const tree=sem.tree;const outer=z247(tree,sem.parents,expr_ni);const p=sem.parents[outer];if (p==0) return null;const pn:Ast.Node.Index=@enumFromInt(p);const ptag=tree.nodeTag(pn);if (ptag==.assign) {const al,const ar=tree.nodeData(pn).node_and_node;if (@intFromEnum(ar)==outer) {const alu=unwrapGrouped(tree,al);if (tree.nodeTag(alu)==.identifier) {if (sem.resolveIdent(tree.firstToken(alu),tree.getNodeSource(alu))) |rl| {if (!rl.shadowed and !rl.decl.is_global_or_container and rl.decl.ty_str.len==0 and rl.decl.init_str.len > 0) {if (sem.resolveIdent(rl.decl.scope_first_tok,rl.decl.init_str)) |rp| {if (!rp.shadowed and rp.decl.ty_str.len > 0) {return sem.canonType(rp.decl.ty_str);}}}}}}}switch (ptag) {.struct_init_dot_two,.struct_init_dot_two_comma,.struct_init_dot,.struct_init_dot_comma=>{var sbuf:[2]Ast.Node.Index=undefined;if (tree.fullStructInit(&sbuf,pn)) |si| {if (z60(sem,p)) |psink| {if (psink.kind!=.outer_as_branch) {if (z68(psink.ty)) |sname| {for (si.ast.fields) |fv| {
if (@intFromEnum(fv)==outer or @intFromEnum(unwrapGrouped(tree,fv))==@intFromEnum(unwrapGrouped(tree,@enumFromInt(expr_ni)))) {const fv_f=tree.firstToken(fv);if (fv_f>=3 and tree.tokenTag(fv_f - 1)==.equal and tree.tokenTag(fv_f - 2)==.identifier and tree.tokenTag(fv_f - 3)==.period) {const fname=tree.tokenSlice(fv_f - 2);var kbuf:[256]u8=undefined;
if (std.fmt.bufPrint(&kbuf,"{s}.{s}",.{ sname,fname })) |k| {
if (sem.struct_fields.get(k)) |fty| {if (fty.len > 0) return sem.canonType(fty);}} else |_| {}}}}}}}}},else=>{},}return null;}fn z253(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?[]const u8 {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (tree.nodeTag(u)!=.identifier) return null;const nm=tree.getNodeSource(u);const ri=sem.resolveIdent(tree.firstToken(u),nm) orelse return null;if (ri.shadowed or ri.decl.is_global_or_container) return null;if (ri.decl.ty_str.len > 0) return sem.canonType(ri.decl.ty_str);if (ri.decl.is_const and ri.decl.init_str.len > 0) {if (sem.resolveIdent(ri.decl.scope_first_tok,ri.decl.init_str)) |rp| {if (!rp.shadowed and rp.decl.ty_str.len > 0) {return sem.canonType(rp.decl.ty_str);}}}return null;}fn z173(sem:*const SemanticIndex,raw_n:Ast.Node.Index) bool {const tree=sem.tree;const nf=tree.firstToken(raw_n);const nl=tree.lastToken(raw_n);for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < nf or kl > nl) continue;switch (tree.nodeTag(kn)) {.identifier=>{const inm=tree.getNodeSource(kn);if (sem.resolveIdent(kf,inm)) |ri| {
if (std.mem.indexOf(u8,ri.decl.ty_str,"volatile")!=null) return false;}
},.number_literal,.char_literal,.grouped_expression,.unwrap_optional,.array_access,.field_access=>{},else=>return false,}}return true;}fn z157(sem:*const SemanticIndex,use_node:Ast.Node.Index,hi_node:Ast.Node.Index,lo_node:Ast.Node.Index,narrow_u:[]const u8,) bool {const tree=sem.tree;if (tree.nodeTag(hi_node)!=.identifier or tree.nodeTag(lo_node)!=.identifier) return false;const hi_name=tree.getNodeSource(hi_node);const lo_name=tree.getNodeSource(lo_node);if (std.mem.eql(u8,hi_name,lo_name)) return false;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return false;const r_hi=sem.resolveIdent(use_tok,hi_name) orelse return false;const r_lo=sem.resolveIdent(use_tok,lo_name) orelse return false;if (r_hi.shadowed or r_lo.shadowed or r_hi.decl.is_global_or_container or r_lo.decl.is_global_or_container) return false;if (r_hi.decl.is_const or r_lo.decl.is_const) return false;if (!std.mem.eql(u8,sem.canonType(r_hi.decl.ty_str),narrow_u) or !std.mem.eql(u8,sem.canonType(r_lo.decl.ty_str),narrow_u)) return false;if (r_hi.decl.scope_first_tok!=r_lo.decl.scope_first_tok) return false;
if (z90(tree,hi_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;if (z90(tree,lo_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;var lo_decl_n:?Ast.Node.Index=null;var hi_decl_n:?Ast.Node.Index=null;
var lo_init_s:[]const u8="";
var hi_init_s:[]const u8="";
var decl_min_tok:Ast.TokenIndex=std.math.maxInt(Ast.TokenIndex);var decl_max_tok:Ast.TokenIndex=0;for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < f_scope.body_first_tok or kl > f_scope.body_last_tok) continue;if (tree.fullVarDecl(kn)) |vd| {const ntok=vd.ast.mut_token + 1;if (tree.tokenTag(ntok)==.identifier) {const vnm=tree.tokenSlice(ntok);if (std.mem.eql(u8,vnm,lo_name)) {if (lo_decl_n!=null or kl>=use_tok) return false;const in_n=vd.ast.init_node.unwrap() orelse return false;if (!z173(sem,in_n)) return false;lo_init_s=trimSrc(tree,unwrapGrouped(tree,in_n));lo_decl_n=kn;if (kf < decl_min_tok) decl_min_tok=kf;if (kl > decl_max_tok) decl_max_tok=kl;} else if (std.mem.eql(u8,vnm,hi_name)) {if (hi_decl_n!=null or kl>=use_tok) return false;const in_n=vd.ast.init_node.unwrap() orelse return false;if (!z173(sem,in_n)) return false;hi_init_s=trimSrc(tree,unwrapGrouped(tree,in_n));hi_decl_n=kn;if (kf < decl_min_tok) decl_min_tok=kf;if (kl > decl_max_tok) decl_max_tok=kl;}}}}if (lo_decl_n==null or hi_decl_n==null) return false;
if (lo_init_s.len==0 or std.mem.eql(u8,lo_init_s,"undefined") or !std.mem.eql(u8,lo_init_s,hi_init_s)) return false;
for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < f_scope.body_first_tok or kl > f_scope.body_last_tok) continue;const ktag=tree.nodeTag(kn);if (kf>=decl_min_tok and kl<=decl_max_tok and kn!=lo_decl_n.? and kn!=hi_decl_n.?) {if (ktag==.assign or ktag==.call or ktag==.call_one or ktag==.call_comma or ktag==.call_one_comma) return false;}switch (ktag) {.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_bit_and,.assign_bit_or,.assign_bit_xor,.assign_shl,.assign_shl_sat,.assign_shr,=> {const al,_=tree.nodeData(kn).node_and_node;if (z62(tree,unwrapGrouped(tree,al))) |bn| {if (std.mem.eql(u8,bn,lo_name) or std.mem.eql(u8,bn,hi_name)) return false;}},.assign=>{const al,const ar=tree.nodeData(kn).node_and_node;const alu=unwrapGrouped(tree,al);const aru=unwrapGrouped(tree,ar);if (z62(tree,alu)) |bn| {const is_lo=std.mem.eql(u8,bn,lo_name);const is_hi=std.mem.eql(u8,bn,hi_name);if (is_lo or is_hi) {if (tree.nodeTag(alu)!=.identifier) return false;if (!z173(sem,aru)) return false;
if (hasAnyIdentRefInTokenRange(tree,tree.firstToken(aru),tree.lastToken(aru),lo_name) or
hasAnyIdentRefInTokenRange(tree,tree.firstToken(aru),tree.lastToken(aru),hi_name)) return false;const rhs_s=trimSrc(tree,aru);var p_asg=sem.parents[idx];if (p_asg==0) return false;const p1_n:Ast.Node.Index=@enumFromInt(p_asg);const p1_tag=tree.nodeTag(p1_n);if (p1_tag==.block or p1_tag==.block_semicolon or p1_tag==.block_two or p1_tag==.block_two_semicolon) {var sbuf:[2]Ast.Node.Index=undefined;const stmts=z69(tree,p1_n,&sbuf) orelse return false;if (stmts.len!=1) return false;p_asg=sem.parents[p_asg];}if (p_asg==0) return false;const if_n:Ast.Node.Index=@enumFromInt(p_asg);const fi=tree.fullIf(if_n) orelse return false;if (fi.ast.else_expr!=.none) return false;if (kf < tree.firstToken(fi.ast.then_expr) or kl > tree.lastToken(fi.ast.then_expr)) return false;const cu=unwrapGrouped(tree,fi.ast.cond_expr);const ctag=tree.nodeTag(cu);if (!isComparisonTagV29(ctag) or ctag==.equal_equal or ctag==.bang_equal) return false;const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);var guard_ok=false;if (is_lo) {
if ((ctag==.less_than or ctag==.less_or_equal) and tree.nodeTag(cru)==.identifier and std.mem.eql(u8,tree.getNodeSource(cru),lo_name) and std.mem.eql(u8,trimSrc(tree,clu),rhs_s)) guard_ok=true;if ((ctag==.greater_than or ctag==.greater_or_equal) and tree.nodeTag(clu)==.identifier and std.mem.eql(u8,tree.getNodeSource(clu),lo_name) and std.mem.eql(u8,trimSrc(tree,cru),rhs_s)) guard_ok=true;} else {if ((ctag==.greater_than or ctag==.greater_or_equal) and tree.nodeTag(cru)==.identifier and std.mem.eql(u8,tree.getNodeSource(cru),hi_name) and std.mem.eql(u8,trimSrc(tree,clu),rhs_s)) guard_ok=true;if ((ctag==.less_than or ctag==.less_or_equal) and tree.nodeTag(clu)==.identifier and std.mem.eql(u8,tree.getNodeSource(clu),hi_name) and std.mem.eql(u8,trimSrc(tree,cru),rhs_s)) guard_ok=true;}if (!guard_ok) return false;}}},else=>{},}}return true;}fn z243(sem:*const SemanticIndex,ni:u32) ?[]const u8 {if (z60(sem,ni)) |ts| {
if (ts.kind!=.outer_as_branch and (std.mem.eql(u8,ts.ty,"u8") or std.mem.eql(u8,ts.ty,"u16"))) {
return ts.ty;}}const tree=sem.tree;const outer=z247(tree,sem.parents,ni);const p=sem.parents[outer];if (p==0) return null;const fi=tree.fullIf(@enumFromInt(p)) orelse return null;const else_n=fi.ast.else_expr.unwrap() orelse return null;const then_u=unwrapGrouped(tree,fi.ast.then_expr);const else_u=unwrapGrouped(tree,else_n);const sib_u=if (@intFromEnum(then_u)==ni)
else_u
else if (@intFromEnum(else_u)==ni)
then_u
else
return null;if (!isNonNegLitNode(tree,sib_u)) return null;const ps=z60(sem,p) orelse return null;
if (ps.kind==.outer_as_branch or (!std.mem.eql(u8,ps.ty,"u8") and !std.mem.eql(u8,ps.ty,"u16"))) return null;
const max_s=maxValueOfNarrowInt(ps.ty) orelse return null;const sv=parseNonNegIntOrCharLit(trimSrc(tree,sib_u)) orelse return null;if (sv<=max_s) return ps.ty;return null;}fn z238(sem:*const SemanticIndex,use_node:Ast.Node.Index,s_raw:Ast.Node.Index) ?u128 {const tree=sem.tree;const su=unwrapGrouped(tree,s_raw);if (tree.nodeTag(su)==.bit_and) {const al,const ar=tree.nodeData(su).node_and_node;const alu=unwrapGrouped(tree,al);const aru=unwrapGrouped(tree,ar);if (isNonNegLitNode(tree,aru)) {if (exactStaticType(sem,alu,0)) |aty| {
if (isUnsignedIntAtLeast2(aty) or std.mem.eql(u8,aty,"u1")) {
return parseNonNegIntOrCharLit(trimSrc(tree,aru));}}}}var v_node=su;var sub_lo_opt:?u128=null;if (tree.nodeTag(su)==.sub_wrap) {const sl,const sr=tree.nodeData(su).node_and_node;const sru=unwrapGrouped(tree,sr);if (!isNonNegLitNode(tree,sru)) return null;sub_lo_opt=parseNonNegIntOrCharLit(trimSrc(tree,sru)) orelse return null;v_node=unwrapGrouped(tree,sl);}if (!z173(sem,v_node)) return null;const v_ty=z252(sem,use_node,v_node,0) orelse return null;if (!isUnsignedIntAtLeast2(v_ty)) return null;const base_v=z62(tree,v_node) orelse return null;const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return null;const addr_end_tok=if (tree.nodeTag(v_node)==.identifier) f_scope.body_last_tok else tree.lastToken(use_node);if (z90(tree,base_v,f_scope.body_first_tok,addr_end_tok)) return null;const v_str=trimSrc(tree,v_node);const may_alias=(tree.nodeTag(v_node)!=.identifier);var p=sem.parents[@intFromEnum(use_node)];while (p!=0) :(p=sem.parents[p]) {const pn:Ast.Node.Index=@enumFromInt(pn_blk:{ break :pn_blk p;});const ptag=tree.nodeTag(pn);if (isLoopAstTag(ptag)) break;
if (ptag==.@"if" or ptag==.if_simple) {
if (tree.fullIf(pn)) |fi| {const tf=tree.firstToken(fi.ast.then_expr);const tl=tree.lastToken(fi.ast.then_expr);if (use_tok>=tf and use_tok<=tl) {const cf=tree.firstToken(fi.ast.cond_expr);if (z259(sem,cf,use_tok,base_v) and
!z93(tree,v_str,base_v,v_str,base_v,may_alias,cf,tree.lastToken(use_node),1,0,null)){const cu=unwrapGrouped(tree,fi.ast.cond_expr);const ctag=tree.nodeTag(cu);if (sub_lo_opt==null) {if (ctag==.less_or_equal or ctag==.less_than) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (std.mem.eql(u8,trimSrc(tree,clu),v_str) and isNonNegLitNode(tree,cru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,cru))) |lv| {if (ctag==.less_than) {if (lv>=1) return lv - 1;} else {return lv;}}}}} else if (ctag==.bool_and) {const sub_lo=sub_lo_opt.?;const bl,const br=tree.nodeData(cu).node_and_node;const blu=unwrapGrouped(tree,bl);const bru=unwrapGrouped(tree,br);const b1t=tree.nodeTag(blu);const b2t=tree.nodeTag(bru);if ((b1t==.greater_or_equal or b1t==.greater_than) and (b2t==.less_or_equal or b2t==.less_than)) {const l1,const r1=tree.nodeData(blu).node_and_node;const l2,const r2=tree.nodeData(bru).node_and_node;const l1u=unwrapGrouped(tree,l1);const r1u=unwrapGrouped(tree,r1);const l2u=unwrapGrouped(tree,l2);const r2u=unwrapGrouped(tree,r2);if (std.mem.eql(u8,trimSrc(tree,l1u),v_str) and std.mem.eql(u8,trimSrc(tree,l2u),v_str) and
isNonNegLitNode(tree,r1u) and isNonNegLitNode(tree,r2u)){const raw_lo=parseNonNegIntOrCharLit(trimSrc(tree,r1u)) orelse return null;const raw_hi=parseNonNegIntOrCharLit(trimSrc(tree,r2u)) orelse return null;const eff_lo=if (b1t==.greater_than) raw_lo + 1 else raw_lo;if (b2t==.less_than and raw_hi==0) return null;const eff_hi=if (b2t==.less_than) raw_hi - 1 else raw_hi;if (eff_lo>=sub_lo and eff_lo<=eff_hi) {return eff_hi - sub_lo;}}}}}}}}}return null;}fn z89(tree:*const Ast,var_name:[]const u8,start_tok:Ast.TokenIndex,end_tok:Ast.TokenIndex) bool {for (1..tree.nodes.len) |idx| {const kn:Ast.Node.Index=@enumFromInt(idx);const kf=tree.firstToken(kn);const kl=tree.lastToken(kn);if (kf < start_tok or kl > end_tok) continue;switch (tree.nodeTag(kn)) {.assign,.assign_add,.assign_add_wrap,.assign_add_sat,.assign_sub,.assign_sub_wrap,.assign_sub_sat,.assign_mul,.assign_mul_wrap,.assign_mul_sat,.assign_div,.assign_mod,.assign_bit_and,.assign_bit_or,.assign_bit_xor,.assign_shl,.assign_shl_sat,.assign_shr,=> {const al,_=tree.nodeData(kn).node_and_node;if (z62(tree,unwrapGrouped(tree,al))) |bn| {if (std.mem.eql(u8,bn,var_name)) return true;}},else=>{},}}return false;}
fn z268(tree:*const Ast,raw_stmt:Ast.Node.Index) bool {const u=unwrapGrouped(tree,raw_stmt);
if (tree.nodeTag(u)==.@"return") return true;
var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,u,&sbuf)) |stmts| {
if (stmts.len>=1 and tree.nodeTag(unwrapGrouped(tree,stmts[stmts.len - 1]))==.@"return") return true;}
return false;}fn z212(sem:*const SemanticIndex,use_node:Ast.Node.Index,v_node:Ast.Node.Index) bool {const tree=sem.tree;if (tree.nodeTag(v_node)!=.identifier) return false;const v_name=tree.getNodeSource(v_node);
if (!std.mem.eql(u8,exactStaticType(sem,v_node,0) orelse "","u8")) return false;
const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return false;const rv=sem.resolveIdent(use_tok,v_name) orelse return false;if (rv.shadowed or rv.decl.is_global_or_container) return false;if (z90(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;if (z89(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;var p_blk=sem.parents[@intFromEnum(use_node)];while (p_blk!=0) :(p_blk=sem.parents[p_blk]) {const bn:Ast.Node.Index=@enumFromInt(p_blk);var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,bn,&sbuf)) |stmts| {var has_nz=false;var has_lt8=false;for (stmts) |st| {if (tree.firstToken(st)>=use_tok) break;if (tree.fullIf(st)) |fi| {if (fi.ast.else_expr==.none and z268(tree,fi.ast.then_expr)) {const cu=unwrapGrouped(tree,fi.ast.cond_expr);const ctag=tree.nodeTag(cu);if (isComparisonTagV29(ctag)) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(clu)==.identifier and std.mem.eql(u8,tree.getNodeSource(clu),v_name) and isNonNegLitNode(tree,cru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,cru))) |lv| {
if ((ctag==.equal_equal and lv==0) or (ctag==.less_or_equal and lv==0) or (ctag==.less_than and lv==1)) has_nz=true;if ((ctag==.greater_or_equal and lv<=8) or (ctag==.greater_than and lv<=7)) has_lt8=true;}}}}}}if (has_nz and has_lt8) return true;}}return false;}fn z143(sem:*const SemanticIndex,use_node:Ast.Node.Index,v_node:Ast.Node.Index) bool {const tree=sem.tree;if (tree.nodeTag(v_node)!=.identifier) return false;const v_name=tree.getNodeSource(v_node);
if (!std.mem.eql(u8,exactStaticType(sem,v_node,0) orelse "","i32")) return false;
const use_tok=tree.firstToken(use_node);const f_scope=sem.enclosingFn(use_tok) orelse return false;const rv=sem.resolveIdent(use_tok,v_name) orelse return false;if (rv.shadowed or rv.decl.is_global_or_container) return false;if (z90(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;if (z89(tree,v_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;var p_blk=sem.parents[@intFromEnum(use_node)];while (p_blk!=0) :(p_blk=sem.parents[p_blk]) {const bn:Ast.Node.Index=@enumFromInt(p_blk);var sbuf:[2]Ast.Node.Index=undefined;if (z69(tree,bn,&sbuf)) |stmts| {for (stmts) |st| {if (tree.firstToken(st)>=use_tok) break;if (tree.fullIf(st)) |fi| {if (fi.ast.else_expr==.none and z268(tree,fi.ast.then_expr)) {var disj:[16]Ast.Node.Index=undefined;var d_cnt:usize=0;z15(tree,fi.ast.cond_expr,&disj,&d_cnt);for (disj[0..d_cnt]) |dn| {const dtag=tree.nodeTag(dn);if (dtag==.less_than or dtag==.greater_than) {const dl,const dr=tree.nodeData(dn).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (dtag==.less_than and tree.nodeTag(dlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(dlu),v_name) and isNonNegLitNode(tree,dru)) {
if ((parseNonNegIntOrCharLit(trimSrc(tree,dru)) orelse 1)==0) return true;}if (dtag==.greater_than and tree.nodeTag(dru)==.identifier and std.mem.eql(u8,tree.getNodeSource(dru),v_name) and isNonNegLitNode(tree,dlu)) {if ((parseNonNegIntOrCharLit(trimSrc(tree,dlu)) orelse 1)==0) return true;}}}}}}}}return false;}fn isComparisonTagV29(tag:Ast.Node.Tag) bool {return switch (tag) {.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal=>true,else=>false,};}fn z169(ty_a:[]const u8,ty_b:[]const u8) bool {
if ((std.mem.eql(u8,ty_a,"usize") and std.mem.eql(u8,ty_b,"isize")) or
(std.mem.eql(u8,ty_a,"isize") and std.mem.eql(u8,ty_b,"usize"))) return true;
if (z246(ty_a)) |opp| {return std.mem.eql(u8,opp,ty_b);}return false;}fn z229(sem:*const SemanticIndex,raw_as_uk:Ast.Node.Index,) ?struct { u_ty:[]const u8,mask_hex:[]const u8,x_node:Ast.Node.Index,x_signed_ty:[]const u8 } {const tree=sem.tree;const u=unwrapGrouped(tree,raw_as_uk);var b_uk:[2]Ast.Node.Index=undefined;const bc_uk=z283(tree,&b_uk,u) orelse return null;
if (!std.mem.eql(u8,bc_uk.name,"@as") or bc_uk.params.len!=2) return null;
const uk_ty=sem.canonType(trimSrc(tree,bc_uk.params[0]));
const ik_expected:[]const u8=if (std.mem.eql(u8,uk_ty,"u8"))
"i8"
else if (std.mem.eql(u8,uk_ty,"u16"))
"i16"
else
return null;
const mask_hex:[]const u8=if (std.mem.eql(u8,uk_ty,"u8")) "0xff" else "0xffff";
const p_bc=unwrapGrouped(tree,bc_uk.params[1]);var b_bc:[2]Ast.Node.Index=undefined;const bc_mid=z283(tree,&b_bc,p_bc) orelse return null;
if (!std.mem.eql(u8,bc_mid.name,"@bitCast") or bc_mid.params.len!=1) return null;
const p_ik=unwrapGrouped(tree,bc_mid.params[0]);var b_ik:[2]Ast.Node.Index=undefined;const bc_ik=z283(tree,&b_ik,p_ik) orelse return null;
if (!std.mem.eql(u8,bc_ik.name,"@as") or bc_ik.params.len!=2) return null;
if (!std.mem.eql(u8,sem.canonType(trimSrc(tree,bc_ik.params[0])),ik_expected)) return null;const p_tr=unwrapGrouped(tree,bc_ik.params[1]);var b_tr:[2]Ast.Node.Index=undefined;const bc_tr=z283(tree,&b_tr,p_tr) orelse return null;
if (!std.mem.eql(u8,bc_tr.name,"@truncate") or bc_tr.params.len!=1) return null;
const x_n=unwrapGrouped(tree,bc_tr.params[0]);if (z42(tree,x_n)) return null;const x_ty=exactStaticType(sem,x_n,0) orelse return null;
if (!std.mem.eql(u8,x_ty,"i32") and !std.mem.eql(u8,x_ty,"i64")) return null;
return .{ .u_ty=uk_ty,.mask_hex=mask_hex,.x_node=x_n,.x_signed_ty=x_ty };}fn z205(sem:*const SemanticIndex,raw_ty_node:Ast.Node.Index) bool {const t=sem.canonType(trimSrc(sem.tree,raw_ty_node));
if (std.mem.startsWith(u8,t,"*") or std.mem.startsWith(u8,t,"[*]") or std.mem.startsWith(u8,t,"[*:0]") or
std.mem.startsWith(u8,t,"?*") or std.mem.startsWith(u8,t,"?[*]") or std.mem.startsWith(u8,t,"?[*:0]")){
return std.mem.indexOf(u8,t,"[]")==null;}
return std.mem.eql(u8,t,"u8") or std.mem.eql(u8,t,"i8") or
std.mem.eql(u8,t,"u16") or std.mem.eql(u8,t,"i16") or
std.mem.eql(u8,t,"u32") or std.mem.eql(u8,t,"i32") or
std.mem.eql(u8,t,"u64") or std.mem.eql(u8,t,"i64") or
std.mem.eql(u8,t,"usize") or std.mem.eql(u8,t,"isize") or
std.mem.eql(u8,t,"f32") or std.mem.eql(u8,t,"f64") or
std.mem.eql(u8,t,"bool");}
fn z15(tree:*const Ast,raw_n:Ast.Node.Index,out:*[16]Ast.Node.Index,count:*usize) void {const u=unwrapGrouped(tree,raw_n);if (tree.nodeTag(u)==.bool_or) {const l,const r=tree.nodeData(u).node_and_node;z15(tree,l,out,count);z15(tree,r,out,count);} else if (count.* < out.len) {out[count.*]=u;count.* += 1;}}fn z145(sem:*const SemanticIndex,cmp_node:Ast.Node.Index,x_ident_node:Ast.Node.Index,src_ty:[]const u8,sub_u:[]const u8,) bool {const tree=sem.tree;if (tree.nodeTag(x_ident_node)!=.identifier) return false;const x_name=tree.getNodeSource(x_ident_node);const cmp_tok=tree.firstToken(cmp_node);const f_scope=sem.enclosingFn(cmp_tok) orelse return false;const rx=sem.resolveIdent(cmp_tok,x_name) orelse return false;if (rx.shadowed or rx.decl.is_global_or_container) return false;if (z90(tree,x_name,f_scope.body_first_tok,f_scope.body_last_tok)) return false;const max_sub=maxValueOfNarrowInt(sub_u) orelse return false;
const src_is_signed=(src_ty.len > 0 and src_ty[0]=='i');{
var disj:[16]Ast.Node.Index=undefined;var d_cnt:usize=0;var cur_u32=z247(tree,sem.parents,@intFromEnum(cmp_node));var top_or_u32=cur_u32;while (sem.parents[cur_u32]!=0) {const p_u32=sem.parents[cur_u32];const pn:Ast.Node.Index=@enumFromInt(p_u32);const ptag=tree.nodeTag(pn);if (ptag==.grouped_expression) {cur_u32=p_u32;continue;}if (ptag==.bool_or) {const ol,const or_r=tree.nodeData(pn).node_and_node;if (@intFromEnum(or_r)==cur_u32 or @intFromEnum(unwrapGrouped(tree,or_r))==@intFromEnum(unwrapGrouped(tree,@enumFromInt(cur_u32)))) {z15(tree,ol,&disj,&d_cnt);top_or_u32=p_u32;cur_u32=p_u32;continue;}}break;}if (d_cnt > 0) {const top_n:Ast.Node.Index=@enumFromInt(top_or_u32);const or_f=tree.firstToken(top_n);const or_l=tree.lastToken(cmp_node);if (z259(sem,or_f,cmp_tok,x_name) and
!z93(tree,x_name,x_name,x_name,x_name,false,or_f,or_l,1,0,null)){var has_nonneg=!src_is_signed;var has_upper=false;for (disj[0..d_cnt]) |dn| {const dtag=tree.nodeTag(dn);if (dtag==.less_than or dtag==.greater_than or dtag==.greater_or_equal or dtag==.less_or_equal) {const dl,const dr=tree.nodeData(dn).node_and_node;const dlu=unwrapGrouped(tree,dl);const dru=unwrapGrouped(tree,dr);if (dtag==.less_than and tree.nodeTag(dlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(dlu),x_name) and isNonNegLitNode(tree,dru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,dru))) |zv| {if (zv==0) has_nonneg=true;}} else if (dtag==.greater_than and tree.nodeTag(dru)==.identifier and std.mem.eql(u8,tree.getNodeSource(dru),x_name) and isNonNegLitNode(tree,dlu)) {if (parseNonNegIntOrCharLit(trimSrc(tree,dlu))) |zv| {if (zv==0) has_nonneg=true;}}var bound_opt:?struct { bnode:Ast.Node.Index,strict_lt_on_not_taken:bool }=null;if ((dtag==.greater_or_equal or dtag==.greater_than) and tree.nodeTag(dlu)==.identifier and std.mem.eql(u8,tree.getNodeSource(dlu),x_name)) {bound_opt=.{ .bnode=dru,.strict_lt_on_not_taken=(dtag==.greater_or_equal) };
} else if ((dtag==.less_or_equal or dtag==.less_than) and tree.nodeTag(dru)==.identifier and std.mem.eql(u8,tree.getNodeSource(dru),x_name)) {bound_opt=.{ .bnode=dlu,.strict_lt_on_not_taken=(dtag==.less_or_equal) };}if (bound_opt) |bi| {if (isNonNegLitNode(tree,bi.bnode)) {if (parseNonNegIntOrCharLit(trimSrc(tree,bi.bnode))) |bv| {const lim_max=if (bi.strict_lt_on_not_taken) max_sub + 1 else max_sub;if (bv<=lim_max) has_upper=true;}} else if (!isAsBuiltinCallNode(tree,bi.bnode) and !isDestInferredCastBuiltin(tree,bi.bnode) and !z42(tree,bi.bnode)) {if (exactStaticType(sem,bi.bnode,0)) |bty| {if (std.mem.eql(u8,bty,sub_u) or (isUnsignedIntAtLeast2(bty) and isStrictValueSubtype(bty,sub_u))) {has_upper=true;}}}}}}if (has_nonneg and has_upper) return true;}}}if (!src_is_signed) {var stmt_node=cmp_node;var sp_cur=sem.parents[@intFromEnum(cmp_node)];while (sp_cur!=0) :(sp_cur=sem.parents[sp_cur]) {const sp_n:Ast.Node.Index=@enumFromInt(sp_cur);const sp_tag=tree.nodeTag(sp_n);if (sp_tag==.block or sp_tag==.block_semicolon or sp_tag==.block_two or sp_tag==.block_two_semicolon or isLoopAstTag(sp_tag)) {break;}stmt_node=sp_n;}const stmt_last_tok=tree.lastToken(stmt_node);
var p=sem.parents[@intFromEnum(cmp_node)];while (p!=0) :(p=sem.parents[p]) {const pn:Ast.Node.Index=@enumFromInt(p);const ptag=tree.nodeTag(pn);
if (ptag==.@"while" or ptag==.while_simple or ptag==.while_cont) {
if (tree.fullWhile(pn)) |fw| {const body_f=tree.firstToken(fw.ast.then_expr);const body_l=tree.lastToken(fw.ast.then_expr);if (cmp_tok>=body_f and cmp_tok<=body_l) {const cu=unwrapGrouped(tree,fw.ast.cond_expr);const ctag=tree.nodeTag(cu);if (ctag==.less_than or ctag==.less_or_equal) {const cl,const cr=tree.nodeData(cu).node_and_node;const clu=unwrapGrouped(tree,cl);const cru=unwrapGrouped(tree,cr);if (tree.nodeTag(clu)==.identifier and std.mem.eql(u8,tree.getNodeSource(clu),x_name) and isNonNegLitNode(tree,cru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,cru))) |lv| {const lim_max=if (ctag==.less_than) max_sub + 1 else max_sub;if (lv<=lim_max) {const cond_f=tree.firstToken(fw.ast.cond_expr);var skip_f:Ast.TokenIndex=1;var skip_l:Ast.TokenIndex=0;var has_early_cont=false;if (fw.ast.cont_expr.unwrap()) |ce| {skip_f=tree.firstToken(ce);skip_l=tree.lastToken(ce);var tk=body_f;while (tk<=stmt_last_tok) :(tk += 1) {if (tree.tokenTag(tk)==.keyword_continue) {has_early_cont=true;break;}}}if (!has_early_cont and z259(sem,cond_f,cmp_tok,x_name) and
!z93(tree,x_name,x_name,x_name,x_name,false,cond_f,stmt_last_tok,skip_f,skip_l,null)){return true;}}}}}}}break;}if (isLoopAstTag(ptag)) break;}}return false;}fn z249(ty:[]const u8) ?u16 {
if (std.mem.eql(u8,ty,"usize")) return null;
if (ty.len>=2 and ty[0]=='u') {
const bits=std.fmt.parseInt(u16,ty[1..],10) catch return null;if (bits>=1 and bits<=64) return bits;}return null;}fn z114(sem:*const SemanticIndex,raw_amt:Ast.Node.Index,sink_bits:u16) bool {const tree=sem.tree;const amt=unwrapGrouped(tree,raw_amt);if (z42(tree,amt)) return false;const atag=tree.nodeTag(amt);if (atag==.bit_and) {const al,const ar=tree.nodeData(amt).node_and_node;const alu=unwrapGrouped(tree,al);const aru=unwrapGrouped(tree,ar);if (isNonNegLitNode(tree,aru)) {if (parseNonNegIntOrCharLit(trimSrc(tree,aru))) |mv| {if (mv < sink_bits and !isAsBuiltinCallNode(tree,alu) and !isDestInferredCastBuiltin(tree,alu)) {if (exactStaticType(sem,alu,0)) |ety| {if (isAnyIntType(ety)) return true;}}}} else if (isNonNegLitNode(tree,alu)) {if (parseNonNegIntOrCharLit(trimSrc(tree,alu))) |mv| {if (mv < sink_bits and !isAsBuiltinCallNode(tree,aru) and !isDestInferredCastBuiltin(tree,aru)) {if (exactStaticType(sem,aru,0)) |ety| {if (isAnyIntType(ety)) return true;}}}}return false;}if (atag==.identifier) {if (sem.resolveIdent(tree.firstToken(amt),tree.getNodeSource(amt))) |ri| {if (!ri.shadowed and !ri.is_param and ri.decl.is_const and !ri.decl.is_for_elem_capture) {
if (z7(sem,ri.decl.decl_node)) |ub| {if (ub>=1 and ub<=sink_bits) return true;}}}return false;}if (atag==.mul_wrap or atag==.mul) {const ml,const mr=tree.nodeData(amt).node_and_node;const mlu=unwrapGrouped(tree,ml);const mru=unwrapGrouped(tree,mr);const cap_n=if (isNonNegLitNode(tree,mru)) mlu else if (isNonNegLitNode(tree,mlu)) mru else return false;const lit_n=if (isNonNegLitNode(tree,mru)) mru else mlu;const kv=parseNonNegIntOrCharLit(trimSrc(tree,lit_n)) orelse return false;if (kv==0 or kv > 64) return false;if (tree.nodeTag(cap_n)==.identifier) {if (sem.resolveIdent(tree.firstToken(cap_n),tree.getNodeSource(cap_n))) |ri| {if (!ri.shadowed and !ri.is_param and ri.decl.is_const and !ri.decl.is_for_elem_capture) {if (z7(sem,ri.decl.decl_node)) |ub| {if (ub>=1 and (ub - 1) * kv < sink_bits) return true;}}}}return false;}return false;}fn z75(sem:*const SemanticIndex,raw_cur:Ast.Node.Index,sink_ty:[]const u8,sink_bits:u16,sink_max:u128,shift_ty_node_out:*?Ast.Node.Index,depth:usize,) bool {const tree=sem.tree;const cur=unwrapGrouped(tree,raw_cur);if (z42(tree,cur)) return false;const ctag=tree.nodeTag(cur);if (ctag==.shl) {if (shift_ty_node_out.*!=null) return false;
const sl,const sr=tree.nodeData(cur).node_and_node;const slu=unwrapGrouped(tree,sl);const sru=unwrapGrouped(tree,sr);var b_as:[2]Ast.Node.Index=undefined;const bc_as=z283(tree,&b_as,slu) orelse return false;
if (!std.mem.eql(u8,bc_as.name,"@as") or bc_as.params.len!=2) return false;
if (!std.mem.eql(u8,sem.canonType(trimSrc(tree,bc_as.params[0])),"usize")) return false;
const sh_lhs=unwrapGrouped(tree,bc_as.params[1]);if (isAsBuiltinCallNode(tree,sh_lhs) or isDestInferredCastBuiltin(tree,sh_lhs)) return false;var sh_lhs_ok=false;if (isNonNegLitNode(tree,sh_lhs)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,sh_lhs)) orelse return false;if (lv<=sink_max) sh_lhs_ok=true;} else {const safe_shape=switch (tree.nodeTag(sh_lhs)) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>if (sem.resolveIdent(tree.firstToken(sh_lhs),tree.getNodeSource(sh_lhs))) |ri_s|
(!ri_s.shadowed and (ri_s.is_param or (std.mem.indexOf(u8,ri_s.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri_s.decl.init_str,"@max")==null)))
else
false,else=>false,};if (safe_shape) {if (exactStaticType(sem,sh_lhs,0)) |lty| {
if (!std.mem.eql(u8,lty,"usize") and isUnsignedIntAtLeast2(lty) and
(std.mem.eql(u8,lty,sink_ty) or isStrictValueSubtype(lty,sink_ty))){sh_lhs_ok=true;}}}}if (!sh_lhs_ok) return false;var b_ic:[2]Ast.Node.Index=undefined;const bc_ic=z283(tree,&b_ic,sru) orelse return false;
if (!std.mem.eql(u8,bc_ic.name,"@intCast") or bc_ic.params.len!=1) return false;
if (!z114(sem,bc_ic.params[0],sink_bits)) return false;shift_ty_node_out.*=bc_as.params[0];return true;}if (z278(ctag)!=null) {if (depth>=3) return false;const bl,const br=tree.nodeData(cur).node_and_node;return z75(sem,bl,sink_ty,sink_bits,sink_max,shift_ty_node_out,depth + 1) and
z75(sem,br,sink_ty,sink_bits,sink_max,shift_ty_node_out,depth + 1);}if (isNonNegLitNode(tree,cur)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,cur)) orelse return false;return lv<=sink_max;}if (isAsBuiltinCallNode(tree,cur) or isDestInferredCastBuiltin(tree,cur)) return false;const cty=exactStaticType(sem,cur,0) orelse return false;return std.mem.eql(u8,cty,sink_ty);}fn z203(tree:*const Ast,raw_n:Ast.Node.Index) bool {const u=unwrapGrouped(tree,raw_n);var b:[2]Ast.Node.Index=undefined;const bc=z283(tree,&b,u) orelse return false;return bc.params.len==1 and
(std.mem.eql(u8,bc.name,"@sizeOf") or std.mem.eql(u8,bc.name,"@alignOf") or std.mem.eql(u8,bc.name,"@bitSizeOf"));}
fn z230(sem:*const SemanticIndex,raw_peer:Ast.Node.Index,) ?struct { wide_ty:[]const u8,as_node:Ast.Node.Index } {const tree=sem.tree;const u=unwrapGrouped(tree,raw_peer);const utag=tree.nodeTag(u);if (utag!=.mul_wrap and utag!=.mul) return null;const ml,const mr=tree.nodeData(u).node_and_node;const mlu=unwrapGrouped(tree,ml);const mru=unwrapGrouped(tree,mr);if (isAsNonNegLit(sem,mlu)) |al| {if (z203(tree,mru) and isUnsignedIntAtLeast2(al.ty)) {if (parseNonNegIntOrCharLit(trimSrc(tree,al.lit_node))) |lv| {if (lv>=1) return .{ .wide_ty=al.ty,.as_node=al.as_node };}}} else if (z203(tree,mlu)) {if (isAsNonNegLit(sem,mru)) |ar| {if (isUnsignedIntAtLeast2(ar.ty)) {if (parseNonNegIntOrCharLit(trimSrc(tree,ar.lit_node))) |lv| {if (lv>=1) return .{ .wide_ty=ar.ty,.as_node=ar.as_node };}}}}return null;}fn isConstAddressOf(sem:*const SemanticIndex,addr_sub_raw:Ast.Node.Index) bool {const tree=sem.tree;const addr_sub=unwrapGrouped(tree,addr_sub_raw);const tag=tree.nodeTag(addr_sub);if (tag==.identifier) {if (sem.resolveIdent(tree.firstToken(addr_sub),tree.getNodeSource(addr_sub))) |ri| {if (!ri.shadowed and !ri.is_param and !ri.decl.is_const) return false;}return true;}
if (tag==.field_access) {const base_raw,const ftok=tree.nodeData(addr_sub).node_and_token;const base_n=unwrapGrouped(tree,base_raw);if (tree.nodeTag(base_n)==.identifier) {var kbuf:[256]u8=undefined;
if (std.fmt.bufPrint(&kbuf,"{s}.{s}",.{ tree.getNodeSource(base_n),tree.tokenSlice(ftok) })) |k| {
if (sem.container_var_decls.get(k)) |is_v| {if (is_v) return false;}} else |_| {}}if (tree.nodeTag(base_n)==.deref) {const ptr_n=unwrapGrouped(tree,tree.nodeData(base_n).node);if (exactStaticType(sem,ptr_n,0)) |pty_raw| {
const pty=std.mem.trim(u8,pty_raw," \t\r\n");
if (std.mem.startsWith(u8,pty,"*") and std.mem.indexOf(u8,pty,"const ")==null and std.mem.indexOf(u8,pty,"align(")==null) {
return false;}}return true;}return isConstAddressOf(sem,base_n);}return true;}fn applyDestInferredCastAndShiftPass(gpa:Allocator,current:*[:0]u8,cur_audit:*audit.AuditSummary,mask:RuleMask,rstats:*RuleStats,) !bool {if (!mask.has(.FA4_dest_inferred_cast_and_shift_peel)) return false;var arena=std.heap.ArenaAllocator.init(gpa);defer arena.deinit();const a=arena.allocator();var tree=try Ast.parse(a,current.*,.{ .mode=.zig });if (tree.errors.len!=0) return false;const sem=try buildSemanticIndex(a,&tree);var edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var local_fa7:std.ArrayListUnmanaged(Fa7BridgeSiteEntry)=.empty;var local_fa9_tr:std.ArrayListUnmanaged(Fa9SiteEntry)=.empty;var local_fa9_bc:std.ArrayListUnmanaged(Fa9SiteEntry)=.empty;var n_ic:usize=0;var n_tr:usize=0;var n_bc:usize=0;var n_sh:usize=0;var n_id_ic:usize=0;var n_align_const_ptr:usize=0;var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);const tag=tree.nodeTag(node);if (!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {var b_c33:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_c33,node)) |bc_c33| {
if (std.mem.eql(u8,bc_c33.name,"@truncate") and bc_c33.params.len==1) {
if (z60(&sem,ni)) |dsink33| {
if (dsink33.kind!=.outer_as_branch and (std.mem.eql(u8,dsink33.ty,"u8") or std.mem.eql(u8,dsink33.ty,"u16"))) {
const w_ds33=z249(dsink33.ty).?;const sw_d33=unwrapGrouped(&tree,bc_c33.params[0]);if (tree.nodeTag(sw_d33)==.sub_wrap) {const dl33,const dr33=tree.nodeData(sw_d33).node_and_node;const dlu33=unwrapGrouped(&tree,dl33);const dru33=unwrapGrouped(&tree,dr33);if (isNonNegLitNode(&tree,dru33) and (parseNonNegIntOrCharLit(trimSrc(&tree,dru33)) orelse 0)==1) {var b_d1:[2]Ast.Node.Index=undefined;var b_d2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_d1,dlu33)) |bc_d1| {
if (std.mem.eql(u8,bc_d1.name,"@as") and bc_d1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_d1.params[0])),"u32")) {
if (z283(&tree,&b_d2,unwrapGrouped(&tree,bc_d1.params[1]))) |bc_d2| {
if (std.mem.eql(u8,bc_d2.name,"@bitCast") and bc_d2.params.len==1) {
const sub_d33=unwrapGrouped(&tree,bc_d2.params[0]);if (tree.nodeTag(sub_d33)==.sub) {const sdl33,const sdr33=tree.nodeData(sub_d33).node_and_node;var b_da:[2]Ast.Node.Index=undefined;var b_db:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_da,unwrapGrouped(&tree,sdl33))) |bc_da| {if (z283(&tree,&b_db,unwrapGrouped(&tree,sdr33))) |bc_db| {
if (std.mem.eql(u8,bc_da.name,"@as") and bc_da.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_da.params[0])),"i32") and
std.mem.eql(u8,bc_db.name,"@as") and bc_db.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_db.params[0])),"i32")){
const ax33=unwrapGrouped(&tree,bc_da.params[1]);const bx33=unwrapGrouped(&tree,bc_db.params[1]);if (z173(&sem,ax33) and z173(&sem,bx33) and
!isAsBuiltinCallNode(&tree,ax33) and !isAsBuiltinCallNode(&tree,bx33) and
!z42(&tree,ax33) and !z42(&tree,bx33)){
const aty33=exactStaticType(&sem,ax33,0) orelse "";
const bty33=exactStaticType(&sem,bx33,0) orelse "";
if (std.mem.eql(u8,aty33,dsink33.ty) and std.mem.eql(u8,bty33,dsink33.ty)) {const bias33:u32=(@as(u32,1) << @intCast(w_ds33)) - 1;const sp_d33=nodeSpan(&tree,node);const bs_d33=try safeExprStr(a,&tree,bx33);
const repl_d33=try std.fmt.allocPrint(a,"@truncate((@as(u32, {s}) + 0x{x}) - {s})",.{ trimSrc(&tree,ax33),bias33,bs_d33 });
try edits.append(a,.{ .start=sp_d33.start,.end=sp_d33.end,.replacement=repl_d33,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}}}}}}}}}if ((tag==.slice or tag==.slice_open or tag==.slice_sentinel) and !isInsideTypeOf(&tree,sem.parents,ni)) {if (tree.fullSlice(node)) |sl32| {if (sl32.ast.sentinel==.none) {if (sl32.ast.end.unwrap()) |end_n32| {const ptr_u32=unwrapGrouped(&tree,sl32.ast.sliced);if (!hasAnyEditInsideNode(&tree,edits.items,ptr_u32)) {var b_slc32:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_slc32,ptr_u32)) |bc_slc32| {
if (std.mem.eql(u8,bc_slc32.name,"@as") and bc_slc32.params.len==2) {
const pty32=sem.canonType(trimSrc(&tree,bc_slc32.params[0]));
if (std.mem.eql(u8,pty32,"[*]const u8") or std.mem.eql(u8,pty32,"[*:0]const u8")) {
const str_u32=unwrapGrouped(&tree,bc_slc32.params[1]);if (tree.nodeTag(str_u32)==.string_literal) {if (z45(trimSrc(&tree,str_u32))) |slen32| {const lo_u32=unwrapGrouped(&tree,sl32.ast.start);const hi_u32=unwrapGrouped(&tree,end_n32);if (isNonNegLitNode(&tree,lo_u32) and isNonNegLitNode(&tree,hi_u32)) {const lo_v32=parseNonNegIntOrCharLit(trimSrc(&tree,lo_u32)) orelse (slen32 + 2);const hi_v32=parseNonNegIntOrCharLit(trimSrc(&tree,hi_u32)) orelse (slen32 + 2);if (lo_v32<=hi_v32 and hi_v32<=slen32 + 1) {const sp_slc32=nodeSpan(&tree,ptr_u32);try edits.append(a,.{ .start=sp_slc32.start,.end=sp_slc32.end,.replacement=trimSrc(&tree,str_u32),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}}}}}}if (z278(tag)) |mod_op32| {if (!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z60(&sem,ni)) |msink32| {
if (msink32.kind!=.outer_as_branch and (std.mem.eql(u8,msink32.ty,"u8") or std.mem.eql(u8,msink32.ty,"u16") or std.mem.eql(u8,msink32.ty,"u32"))) {
const w_msink32=z249(msink32.ty).?;const max_msink32:u128=(@as(u128,1) << @intCast(w_msink32)) - 1;const ml32,const mr32=tree.nodeData(node).node_and_node;const mlu32=unwrapGrouped(&tree,ml32);const mru32=unwrapGrouped(&tree,mr32);if (tag==.mul_wrap and isNonNegLitNode(&tree,mru32)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru32))) |mul_c32| {if (mul_c32<=max_msink32) {if (z278(tree.nodeTag(mlu32))) |in_op32| {const il32,const ir32=tree.nodeData(mlu32).node_and_node;const ilu32=unwrapGrouped(&tree,il32);const iru32=unwrapGrouped(&tree,ir32);var b_as32:[2]Ast.Node.Index=undefined;var b_tr32:[2]Ast.Node.Index=undefined;if (!isAsBuiltinCallNode(&tree,ilu32) and !isDestInferredCastBuiltin(&tree,ilu32) and !z42(&tree,ilu32)) {if (exactStaticType(&sem,ilu32,0)) |p_ty32| {if (std.mem.eql(u8,p_ty32,msink32.ty)) {if (z283(&tree,&b_as32,iru32)) |bc_as32| {
if (std.mem.eql(u8,bc_as32.name,"@as") and bc_as32.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_as32.params[0])),msink32.ty)) {
if (z283(&tree,&b_tr32,unwrapGrouped(&tree,bc_as32.params[1]))) |bc_tr32| {
if (std.mem.eql(u8,bc_tr32.name,"@truncate") and bc_tr32.params.len==1) {
const wx32=unwrapGrouped(&tree,bc_tr32.params[0]);if (!isAsBuiltinCallNode(&tree,wx32) and !isDestInferredCastBuiltin(&tree,wx32) and !z42(&tree,wx32)) {if (exactStaticType(&sem,wx32,0)) |w_ty32| {if (z249(w_ty32)) |w_src32| {if (w_src32 > w_msink32) {const ps32=try safeExprStr(a,&tree,ilu32);const ws32=try safeExprStr(a,&tree,wx32);const sp32=nodeSpan(&tree,node);
const repl32=try std.fmt.allocPrint(a,"@truncate(({s} {s} {s}) *% {s})",.{ ps32,in_op32,ws32,trimSrc(&tree,mru32) });
try edits.append(a,.{ .start=sp32.start,.end=sp32.end,.replacement=repl32,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}}}}}}}if (!isAsBuiltinCallNode(&tree,mlu32) and !isDestInferredCastBuiltin(&tree,mlu32) and !z42(&tree,mlu32)) {if (exactStaticType(&sem,mlu32,0)) |lp_ty32| {if (std.mem.eql(u8,lp_ty32,msink32.ty)) {var b_sub_as32:[2]Ast.Node.Index=undefined;var b_sub_tr32:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sub_as32,mru32)) |bc_sub_as32| {
if (std.mem.eql(u8,bc_sub_as32.name,"@as") and bc_sub_as32.params.len==2) {
if (z249(sem.canonType(trimSrc(&tree,bc_sub_as32.params[0])))) |w_sub32| {if (w_sub32>=1 and w_sub32 < w_msink32) {if (z283(&tree,&b_sub_tr32,unwrapGrouped(&tree,bc_sub_as32.params[1]))) |bc_sub_tr32| {
if (std.mem.eql(u8,bc_sub_tr32.name,"@truncate") and bc_sub_tr32.params.len==1) {
const wx_sub32=unwrapGrouped(&tree,bc_sub_tr32.params[0]);if (!isAsBuiltinCallNode(&tree,wx_sub32) and !isDestInferredCastBuiltin(&tree,wx_sub32) and !z42(&tree,wx_sub32)) {if (exactStaticType(&sem,wx_sub32,0)) |wsrc_ty32| {if (z249(wsrc_ty32)) |w_src_b32| {if (w_msink32 < w_src_b32) {const sub_m32:u64=(@as(u64,1) << @intCast(w_sub32)) - 1;const lps32=try safeExprStr(a,&tree,mlu32);const wxs32=try safeExprStr(a,&tree,wx_sub32);const sp_sub32=nodeSpan(&tree,node);
const repl_sub32=if (sub_m32<=15) try std.fmt.allocPrint(a,"@truncate({s} {s} ({s} & {d}))",.{ lps32,mod_op32,wxs32,sub_m32 }) else try std.fmt.allocPrint(a,"@truncate({s} {s} ({s} & 0x{x}))",.{ lps32,mod_op32,wxs32,sub_m32 });
try edits.append(a,.{ .start=sp_sub32.start,.end=sp_sub32.end,.replacement=repl_sub32,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}}}}}}}}}if ((tag==.add_wrap or tag==.add or tag==.mul_wrap or tag==.mul or tag==.bit_xor or tag==.bit_or or tag==.bit_and or tag==.shl or tag==.shr) and
!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node) and z98(&tree,node)){if (z60(&sem,ni)) |sink_m| {
if (sink_m.kind!=.outer_as_branch and (std.mem.eql(u8,sink_m.ty,"u16") or std.mem.eql(u8,sink_m.ty,"u32") or std.mem.eql(u8,sink_m.ty,"u64") or std.mem.eql(u8,sink_m.ty,"usize"))) {
const cand_tys=[_][]const u8{ "u8","u16" };
var applied_fa47b=false;for (cand_tys) |cty| {if (!isStrictValueSubtype(cty,sink_m.ty)) continue;if (try tryLowerExprToNarrowUnsigned(a,&sem,node,cty,0)) |nl_m| {if (nl_m.has_runtime_type and !nl_m.may_have_high_bits_in_wide and !nl_m.had_wide_overflow and nl_m.casts_saved>=1) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=stripOuterParensIfClean(nl_m.code),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += nl_m.casts_saved;applied_fa47b=true;break;}}}if (applied_fa47b) continue;}}}if (z278(tag)) |tc_op_s| {if (!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z60(&sem,ni)) |sink_tc| {if (sink_tc.kind!=.outer_as_branch) {if (z246(sink_tc.ty)) |orig_tc_ty| {const tc_l,const tc_r=tree.nodeData(node).node_and_node;const tc_lu=unwrapGrouped(&tree,tc_l);const tc_ru=unwrapGrouped(&tree,tc_r);const max_alt_s=z233(sink_tc.ty) orelse 0;const max_orig_s=z233(orig_tc_ty) orelse 0;const max_both_s=@min(max_alt_s,max_orig_s);if (z219(&sem,tc_l,sink_tc.ty,orig_tc_ty)) |x_tc| {if (z219(&sem,tc_r,sink_tc.ty,orig_tc_ty)) |y_tc| {const sp_tc=nodeSpan(&tree,node);const xs=try safeExprStr(a,&tree,x_tc);
const ys=try safeExprStr(a,&tree,y_tc);
const repl_tc=try std.fmt.allocPrint(a,"@bitCast({s} {s} {s})",.{ xs,tc_op_s,ys });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;} else if (isNonNegLitNode(&tree,tc_ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,tc_ru))) |lv_r| {if (lv_r<=max_both_s) {const sp_tc=nodeSpan(&tree,node);const xs=try safeExprStr(a,&tree,x_tc);
const repl_tc=try std.fmt.allocPrint(a,"@bitCast({s} {s} {s})",.{ xs,tc_op_s,trimSrc(&tree,tc_ru) });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}} else if (isNonNegLitNode(&tree,tc_lu)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,tc_lu))) |lv_l| {if (lv_l<=max_both_s) {if (z219(&sem,tc_r,sink_tc.ty,orig_tc_ty)) |y_tc_r| {const sp_tc=nodeSpan(&tree,node);const ys=try safeExprStr(a,&tree,y_tc_r);
const repl_tc=try std.fmt.allocPrint(a,"@bitCast({s} {s} {s})",.{ trimSrc(&tree,tc_lu),tc_op_s,ys });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}} else if (z278(tree.nodeTag(tc_lu))) |tc_op1| {const il1,const ir1=tree.nodeData(tc_lu).node_and_node;const iru1=unwrapGrouped(&tree,ir1);if (z219(&sem,il1,sink_tc.ty,orig_tc_ty)) |x_tc1| {if (isNonNegLitNode(&tree,iru1)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,iru1))) |lv1| {if (lv1<=max_both_s) {var rhs2_ok=false;if (isNonNegLitNode(&tree,tc_ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,tc_ru))) |lv2| {if (lv2<=max_both_s) rhs2_ok=true;}} else if (!isAsBuiltinCallNode(&tree,tc_ru) and !isDestInferredCastBuiltin(&tree,tc_ru) and !z42(&tree,tc_ru)) {if (exactStaticType(&sem,tc_ru,0)) |r_uty| {
if ((std.mem.eql(u8,r_uty,"u8") or std.mem.eql(u8,r_uty,"u16") or std.mem.eql(u8,r_uty,"u32")) and
isStrictValueSubtype(r_uty,orig_tc_ty) and isStrictValueSubtype(r_uty,sink_tc.ty)){rhs2_ok=true;}}}if (rhs2_ok) {const sp_tc=nodeSpan(&tree,node);const xs1=try safeExprStr(a,&tree,x_tc1);const rs2=if (isNonNegLitNode(&tree,tc_ru)) trimSrc(&tree,tc_ru) else try safeExprStr(a,&tree,tc_ru);
const repl_tc=try std.fmt.allocPrint(a,"@bitCast(({s} {s} {s}) {s} {s})",.{ xs1,tc_op1,trimSrc(&tree,iru1),tc_op_s,rs2 });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}if ((tag==.bit_xor or tag==.bit_or or tag==.bit_and or tag==.add_wrap or tag==.sub_wrap or tag==.mul_wrap or tag==.shl) and
!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)){if (z60(&sem,ni)) |sink_r| {
if (sink_r.kind!=.outer_as_branch and isUnsignedIntAtLeast2(sink_r.ty) and !std.mem.eql(u8,sink_r.ty,"usize")) {
if (z40(&sem,node,sink_r.ty)) {if (try z275(a,&sem,node,sink_r.ty,0)) |rt_res| {if (rt_res.wide_ty!=null and rt_res.as_saved>=1) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@truncate({s})",.{stripOuterParensIfClean(rt_res.code)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += rt_res.as_saved;continue;}}}}}}if (tag==.shl or tag==.shl_sat or tag==.shr or tag==.assign_shl or tag==.assign_shl_sat or tag==.assign_shr) {const lhs,const rhs=tree.nodeData(node).node_and_node;if (tag==.shl or tag==.shr) {const lu_sh=unwrapGrouped(&tree,lhs);const ru_sh=unwrapGrouped(&tree,rhs);if (isNonNegLitNode(&tree,ru_sh)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru_sh))) |k_sh| {if (k_sh>=32 and k_sh < 64) {var b_l1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_l1,lu_sh)) |bc_l1| {
if (std.mem.eql(u8,bc_l1.name,"@as") and bc_l1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_l1.params[0])),"usize")) {
const p_bc=unwrapGrouped(&tree,bc_l1.params[1]);var b_l2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_l2,p_bc)) |bc_l2| {
if (std.mem.eql(u8,bc_l2.name,"@bitCast") and bc_l2.params.len==1) {
const p_in=unwrapGrouped(&tree,bc_l2.params[0]);var b_l3:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_l3,p_in)) |bc_l3| {
if (std.mem.eql(u8,bc_l3.name,"@as") and bc_l3.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_l3.params[0])),"isize")) {
if (z60(&sem,ni)) |sh_sink| {
if (std.mem.eql(u8,sh_sink.ty,"u64")) {
const sp_lhs=nodeSpan(&tree,lu_sh);const x_str=trimSrc(&tree,unwrapGrouped(&tree,bc_l3.params[1]));
const repl_lhs=try std.fmt.allocPrint(a,"@as(u64, @bitCast(@as(i64, {s})))",.{x_str});
try edits.append(a,.{ .start=sp_lhs.start,.end=sp_lhs.end,.replacement=repl_lhs,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}}}}}}}}}}}if (exactStaticType(&sem,lhs,0)) |lty| {if (z242(lty)) |min_w| {const ru=unwrapGrouped(&tree,rhs);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,ru)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@intCast") and bc1.params.len==1) {
const p2=unwrapGrouped(&tree,bc1.params[0]);if (z57(&sem,p2)) |atom| {if (atom.val < min_w) {const sp=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=atom.clean_str,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}} else if (tree.nodeTag(p2)==.sub or tree.nodeTag(p2)==.add or tree.nodeTag(p2)==.sub_wrap or tree.nodeTag(p2)==.add_wrap) {const is_sub_op=(tree.nodeTag(p2)==.sub or tree.nodeTag(p2)==.sub_wrap);const slhs,const srhs=tree.nodeData(p2).node_and_node;if (z57(&sem,slhs)) |la| {if (z57(&sem,srhs)) |ra| {const ok_val:?u128=if (is_sub_op) (if (la.val>=ra.val) la.val - ra.val else null) else la.val + ra.val;if (ok_val) |sh_v| {if (sh_v < min_w) {const sp=nodeSpan(&tree,rhs);
const op_c:[]const u8=if (is_sub_op) "-" else "+";
const repl=try std.fmt.allocPrint(a,"({s} {s} {s})",.{ la.clean_str,op_c,ra.clean_str });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}
} else if (tree.nodeTag(p2)==.sub_wrap and !std.mem.eql(u8,lty,"usize") and !std.mem.eql(u8,lty,"isize")) {
if (z113(&sem,srhs)) |nr_sh| {
if ((std.mem.eql(u8,nr_sh.narrow_ty,"u8") or std.mem.eql(u8,nr_sh.narrow_ty,"u16")) and
isUnsignedIntAtLeast2(nr_sh.wide_ty) and !std.mem.eql(u8,nr_sh.wide_ty,"usize")){
const w_ok=(la.val==min_w) or (la.val < min_w and z216(&sem,nr_sh.inner_node,la.val));if (w_ok) {const sp_as=nodeSpan(&tree,nr_sh.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,nr_sh.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}}}
} else if (tree.nodeTag(p2)==.sub_wrap and !std.mem.eql(u8,lty,"usize") and !std.mem.eql(u8,lty,"isize")) {
if (z57(&sem,srhs)) |ra_sub| {if (z113(&sem,slhs)) |nl_sh| {
if ((std.mem.eql(u8,nl_sh.narrow_ty,"u8") or std.mem.eql(u8,nl_sh.narrow_ty,"u16")) and
isUnsignedIntAtLeast2(nl_sh.wide_ty) and !std.mem.eql(u8,nl_sh.wide_ty,"usize")){
if (z8(&sem,node,nl_sh.inner_node,nl_sh.narrow_ty)) |bnds_sh| {if (bnds_sh.lo>=ra_sub.val and (bnds_sh.hi - ra_sub.val) < min_w) {const sp_as=nodeSpan(&tree,nl_sh.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,nl_sh.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}}}}
} else if (tree.nodeTag(p2)==.add_wrap and !std.mem.eql(u8,lty,"usize") and !std.mem.eql(u8,lty,"isize")) {
if (z57(&sem,srhs)) |ra_add| {if (ra_add.val < min_w) {if (z113(&sem,slhs)) |nl_sh| {
if ((std.mem.eql(u8,nl_sh.narrow_ty,"u8") or std.mem.eql(u8,nl_sh.narrow_ty,"u16")) and
isUnsignedIntAtLeast2(nl_sh.wide_ty) and !std.mem.eql(u8,nl_sh.wide_ty,"usize") and
!z42(&tree,nl_sh.inner_node)){const max_x_add:u128=(min_w - 1) - ra_add.val;if ((if (z5(&sem,nl_sh.inner_node,0)) |cmv| cmv<=max_x_add else false) or z216(&sem,nl_sh.inner_node,max_x_add)) {const sp_as=nodeSpan(&tree,nl_sh.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,nl_sh.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}}}}}if (z56(&sem,p2,0)) |sh_ce| {if (sh_ce < min_w) {const sp=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=try safeExprStr(a,&tree,p2),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}
} else if (tree.nodeTag(p2)==.mul_wrap and !std.mem.eql(u8,lty,"usize") and !std.mem.eql(u8,lty,"isize")) {
const mlhs,const mrhs=tree.nodeData(p2).node_and_node;if (z57(&sem,mrhs)) |ra_mul| {if (ra_mul.val > 0 and ra_mul.val < min_w) {if (z113(&sem,mlhs)) |nl_sh| {
if ((std.mem.eql(u8,nl_sh.narrow_ty,"u8") or std.mem.eql(u8,nl_sh.narrow_ty,"u16")) and
isUnsignedIntAtLeast2(nl_sh.wide_ty) and !std.mem.eql(u8,nl_sh.wide_ty,"usize") and
!z42(&tree,nl_sh.inner_node)){const max_x_mul:u128=(min_w - 1) / ra_mul.val;if ((if (z5(&sem,nl_sh.inner_node,0)) |cmv| cmv<=max_x_mul else false) or z216(&sem,nl_sh.inner_node,max_x_mul)) {const sp_as=nodeSpan(&tree,nl_sh.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,nl_sh.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}}}}if (z56(&sem,p2,0)) |sh_ce_m| {if (sh_ce_m < min_w) {const sp=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=try safeExprStr(a,&tree,p2),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}
} else if (isDirectAsTruncateToType(&sem,p2,"u32")) |at_sh| {
if (z120(&sem,at_sh.x_inner)) {const sp_as=nodeSpan(&tree,at_sh.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,at_sh.x_inner),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}} else if (z56(&sem,p2,0)) |sh_ce_any| {if (sh_ce_any < min_w) {const sp=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=try safeExprStr(a,&tree,p2),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}
} else if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2) {
const sh_ty=sem.canonType(trimSrc(&tree,bc1.params[0]));const sh_in=unwrapGrouped(&tree,bc1.params[1]);
const is_unsigned_shift_ty=std.mem.eql(u8,sh_ty,"usize") or (sh_ty.len>=2 and sh_ty[0]=='u' and maxValueOfNarrowInt(sh_ty)!=null);
if (is_unsigned_shift_ty) {if (z233(sh_ty)) |sh_mv| {if (z56(&sem,sh_in,0)) |sh_v| {if (sh_v < min_w and sh_v<=sh_mv) {const sp=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=try safeExprStr(a,&tree,sh_in),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}}}if (z83(lty)) |exp_log2| {if (std.mem.eql(u8,sh_ty,exp_log2) and !z42(&tree,sh_in) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {var log2_peel_ok=false;var b_shin:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_shin,sh_in)) |bc_shin| {
if ((std.mem.eql(u8,bc_shin.name,"@truncate") or std.mem.eql(u8,bc_shin.name,"@intCast")) and bc_shin.params.len==1) {
log2_peel_ok=true;}}if (!log2_peel_ok) {if (exactStaticType(&sem,sh_in,0)) |st_shin| {
if (std.mem.eql(u8,st_shin,exp_log2) or ((isUnsignedIntAtLeast2(st_shin) or std.mem.eql(u8,st_shin,"u1")) and isStrictValueSubtype(st_shin,exp_log2))) {
log2_peel_ok=true;}}}if (log2_peel_ok) {const sp=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=try safeExprStr(a,&tree,sh_in),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_sh += 1;continue;}}}}}}}}var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(&tree,&bbuf,node) orelse continue;
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) {
const as_ty=sem.canonType(trimSrc(&tree,bc.params[0]));const inner=unwrapGrouped(&tree,bc.params[1]);var ibuf:[2]Ast.Node.Index=undefined;if (z283(&tree,&ibuf,inner)) |ibc| {
const is_ic=std.mem.eql(u8,ibc.name,"@intCast");
const is_tr=std.mem.eql(u8,ibc.name,"@truncate");
const is_bc=std.mem.eql(u8,ibc.name,"@bitCast");
if ((is_ic or is_tr or is_bc) and ibc.params.len==1) {const x_node_inner=unwrapGrouped(&tree,ibc.params[0]);const outer_n=z247(&tree,sem.parents,ni);const p_id=sem.parents[outer_n];const p_tag:Ast.Node.Tag=if (p_id!=0) tree.nodeTag(@enumFromInt(p_id)) else .root;const safe_parent=(p_tag!=.address_of and p_tag!=.field_access and p_tag!=.slice and p_tag!=.slice_open and p_tag!=.slice_sentinel);if (safe_parent and isAnyIntType(as_ty)) {if (exactStaticType(&sem,x_node_inner,0)) |xty| {if (std.mem.eql(u8,xty,as_ty)) {const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,x_node_inner);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (is_ic) {n_ic += 1;} else if (is_tr) {n_tr += 1;if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA9a_as_truncate_same_type",.sink_or_target_type=try led.alloc.dupe(u8,as_ty),.operand_type=try led.alloc.dupe(u8,xty),.sink_kind=@tagName(p_tag) });}
} else {n_bc += 1;if (g_site_ledger) |led| {
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA9a_as_bitcast_same_type",.sink_or_target_type=try led.alloc.dupe(u8,as_ty),.operand_type=try led.alloc.dupe(u8,xty),.sink_kind=@tagName(p_tag) });}}
continue;}}}if (safe_parent and is_tr and isUnsignedIntAtLeast2(as_ty) and tree.nodeTag(x_node_inner)==.bit_and) {if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and isUnsignedIntAtLeast2(sink.ty) and isStrictValueSubtype(as_ty,sink.ty)) {if (exactStaticType(&sem,x_node_inner,0)) |xty| {_,const mrhs=tree.nodeData(x_node_inner).node_and_node;const mru=unwrapGrouped(&tree,mrhs);if (isNonNegLitNode(&tree,mru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru))) |mlv| {if (maxValueOfNarrowInt(as_ty)) |mv| {if (mlv<=mv) {if (std.mem.eql(u8,xty,sink.ty)) {const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,x_node_inner);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA10_lowered_narrow_truncate_sink",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,xty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;
} else if (std.mem.eql(u8,xty,"u64") and std.mem.eql(u8,sink.ty,"usize")) {
const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,inner);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}
if (safe_parent and is_tr and (std.mem.eql(u8,as_ty,"u8") or std.mem.eql(u8,as_ty,"u16") or std.mem.eql(u8,as_ty,"u32"))) {
if (try tryLowerExprToNarrowUnsigned(a,&sem,x_node_inner,as_ty,0)) |nl_res| {if (nl_res.casts_saved>=1) {var in_exact_sink=false;if (z60(&sem,ni)) |s_tr| {if (s_tr.kind!=.outer_as_branch and std.mem.eql(u8,s_tr.ty,as_ty)) in_exact_sink=true;}const sp=nodeSpan(&tree,node);const repl=if (in_exact_sink)
stripOuterParensIfClean(nl_res.code)
else if (nl_res.has_runtime_type)
nl_res.code
else
try std.fmt.allocPrint(a,"@as({s}, {s})",.{ as_ty,stripOuterParensIfClean(nl_res.code) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {const sk_name=if (z60(&sem,ni)) |s_tr| @tagName(s_tr.kind) else @tagName(p_tag);
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA10b_as_truncate_narrow_lowered",.sink_or_target_type=try led.alloc.dupe(u8,as_ty),.operand_type=try led.alloc.dupe(u8,as_ty),.sink_kind=sk_name });}
n_tr += 1;continue;}}}if (safe_parent and is_bc) {
const exp_in_i:?[]const u8=if (std.mem.eql(u8,as_ty,"u8")) "i8"
else if (std.mem.eql(u8,as_ty,"u16")) "i16"
else if (std.mem.eql(u8,as_ty,"u32")) "i32"
else null;if (exp_in_i) |in_i_ty| {var b_as_i:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_as_i,x_node_inner)) |bc_as_i| {
if (std.mem.eql(u8,bc_as_i.name,"@as") and bc_as_i.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_as_i.params[0])),in_i_ty)) {
const tr_cand=unwrapGrouped(&tree,bc_as_i.params[1]);var b_tr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr,tr_cand)) |bc_tr| {
if (std.mem.eql(u8,bc_tr.name,"@truncate") and bc_tr.params.len==1) {
const expr_n=unwrapGrouped(&tree,bc_tr.params[0]);if (try tryLowerExprToNarrowUnsigned(a,&sem,expr_n,as_ty,0)) |nl_res| {var in_exact_sink=false;if (z60(&sem,ni)) |s_bc| {if (s_bc.kind!=.outer_as_branch and std.mem.eql(u8,s_bc.ty,as_ty)) in_exact_sink=true;}const sp=nodeSpan(&tree,node);const repl=if (in_exact_sink)
stripOuterParensIfClean(nl_res.code)
else if (nl_res.has_runtime_type)
nl_res.code
else
try std.fmt.allocPrint(a,"@as({s}, {s})",.{ as_ty,stripOuterParensIfClean(nl_res.code) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {const sk_name=if (z60(&sem,ni)) |s_bc| @tagName(s_bc.kind) else @tagName(p_tag);
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA10c_as_signed_truncate_bitcast_narrow_lowered",.sink_or_target_type=try led.alloc.dupe(u8,as_ty),.operand_type=try led.alloc.dupe(u8,as_ty),.sink_kind=sk_name });}
n_bc += 1;continue;}}}}}}}if (safe_parent and is_bc) {
const expected_i_wide:?[]const u8=if (std.mem.eql(u8,as_ty,"u32")) "i32"
else if (std.mem.eql(u8,as_ty,"u64")) "i64"
else if (std.mem.eql(u8,as_ty,"usize")) "isize"
else if (std.mem.eql(u8,as_ty,"u16")) "i16"
else null;if (expected_i_wide) |i_wide| {var b_in:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_in,x_node_inner)) |bc_in| {
if (std.mem.eql(u8,bc_in.name,"@as") and bc_in.params.len==2) {
const mid_ty=sem.canonType(trimSrc(&tree,bc_in.params[0]));if (std.mem.eql(u8,mid_ty,i_wide)) {var orig_x=unwrapGrouped(&tree,bc_in.params[1]);var b_mid:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mid,orig_x)) |bc_mid| {
if (std.mem.eql(u8,bc_mid.name,"@as") and bc_mid.params.len==2) {
const m_ty=sem.canonType(trimSrc(&tree,bc_mid.params[0]));if (isStrictValueSubtype(m_ty,i_wide)) {orig_x=unwrapGrouped(&tree,bc_mid.params[1]);}}}if (!isDestInferredCastBuiltin(&tree,orig_x)) {var bridge_ok=false;if (exactStaticType(&sem,orig_x,0)) |ox_ty| {
if ((isUnsignedIntAtLeast2(ox_ty) or std.mem.eql(u8,ox_ty,"u1")) and isStrictValueSubtype(ox_ty,i_wide)) {
bridge_ok=true;}} else if (isNonNegLitNode(&tree,orig_x)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,orig_x))) |lv| {if (z233(i_wide)) |mv| {if (lv<=mv) bridge_ok=true;}}}if (bridge_ok) {const sp=nodeSpan(&tree,node);const ox_s=trimSrc(&tree,orig_x);
const repl=try std.fmt.allocPrint(a,"@as({s}, {s})",.{ trimSrc(&tree,bc.params[0]),ox_s });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
const op_ty=exactStaticType(&sem,orig_x,0) orelse "literal";
try local_fa7.append(a,.{.doc_idx=led.cur_doc_idx,.file=led.cur_file,.outer_as_type=try led.alloc.dupe(u8,as_ty),.inner_as_type=try led.alloc.dupe(u8,mid_ty),.operand_type=try led.alloc.dupe(u8,op_ty),.parent_tag=@tagName(p_tag),});}if (g_site_ledger) |led| {
const op_ty=exactStaticType(&sem,orig_x,0) orelse "literal";
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA7_unsigned_widen_bitcast_bridge",.sink_or_target_type=try led.alloc.dupe(u8,as_ty),.operand_type=try led.alloc.dupe(u8,op_ty),.sink_kind=@tagName(p_tag) });}
n_bc += 1;continue;}
} else if (std.mem.eql(u8,as_ty,"usize") and std.mem.eql(u8,mid_ty,"isize")) {
var b_ic:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ic,orig_x)) |bc_ic| {
if (std.mem.eql(u8,bc_ic.name,"@intCast") and bc_ic.params.len==1) {
var x_u=unwrapGrouped(&tree,bc_ic.params[0]);var b_as_lit:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_as_lit,x_u)) |bc_al| {
if (std.mem.eql(u8,bc_al.name,"@as") and bc_al.params.len==2 and isAnyIntType(sem.canonType(trimSrc(&tree,bc_al.params[0])))) {
const cand_l=unwrapGrouped(&tree,bc_al.params[1]);if (isNonNegLitNode(&tree,cand_l)) x_u=cand_l;}}var x_is_nonneg_lit=false;var x_is_unsigned=false;
var x_op_ty:[]const u8="literal";
if (isNonNegLitNode(&tree,x_u)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,x_u))) |lv| {if (lv<=std.math.maxInt(i32)) x_is_nonneg_lit=true;}} else if (tree.nodeTag(x_u)==.identifier and blk_c:{if (sem.resolveIdent(tree.firstToken(x_u),tree.getNodeSource(x_u))) |ri| {if (!ri.shadowed and ri.decl.is_const and ri.decl.is_global_or_container) {if (parseNonNegIntOrCharLit(ri.decl.init_str)) |lv| {if (lv<=std.math.maxInt(i32)) break :blk_c true;}}}break :blk_c false;}) {x_is_nonneg_lit=true;} else if (exactStaticType(&sem,x_u,0)) |xty| {
if (std.mem.eql(u8,xty,"u8") or std.mem.eql(u8,xty,"u16") or std.mem.eql(u8,xty,"u32") or std.mem.eql(u8,xty,"usize")) {
x_is_unsigned=true;x_op_ty=xty;}}if (x_is_nonneg_lit or x_is_unsigned) {var in_ptr_or_usize_sink=false;if (z60(&sem,ni)) |s_uz| {
if (s_uz.kind!=.outer_as_branch and std.mem.eql(u8,s_uz.ty,"usize")) in_ptr_or_usize_sink=true;}
if (!in_ptr_or_usize_sink and (p_tag==.add or p_tag==.sub or p_tag==.assign_add or p_tag==.assign_sub)) {const plhs,const prhs=tree.nodeData(@enumFromInt(p_id)).node_and_node;if (@intFromEnum(prhs)==outer_n) {if (exactStaticType(&sem,plhs,0)) |plty| {if (isManyItemPtrType(plty)) in_ptr_or_usize_sink=true;}}}const sp=nodeSpan(&tree,node);
const repl=if (in_ptr_or_usize_sink or std.mem.eql(u8,x_op_ty,"usize"))
try safeExprStr(a,&tree,x_u)
else
try std.fmt.allocPrint(a,"@as(usize, {s})",.{trimSrc(&tree,x_u)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa7.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.outer_as_type="usize",.inner_as_type="isize",.operand_type=try led.alloc.dupe(u8,x_op_ty),.parent_tag=@tagName(p_tag) });
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA7_usize_isize_intcast_bridge",.sink_or_target_type="usize",.operand_type=try led.alloc.dupe(u8,x_op_ty),.sink_kind=@tagName(p_tag) });}
n_bc += 1;continue;}}}}}}
} else if (std.mem.eql(u8,as_ty,"u32") and std.mem.eql(u8,i_wide,"i32") and (tree.nodeTag(x_node_inner)==.shl or tree.nodeTag(x_node_inner)==.shr)) {
const s_lhs,const s_rhs=tree.nodeData(x_node_inner).node_and_node;const s_ru=unwrapGrouped(&tree,s_rhs);if (isNonNegLitNode(&tree,s_ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,s_ru))) |k_v| {var b_sl:[2]Ast.Node.Index=undefined;const s_lu=unwrapGrouped(&tree,s_lhs);if (z283(&tree,&b_sl,s_lu)) |bc_sl| {
if (std.mem.eql(u8,bc_sl.name,"@as") and bc_sl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sl.params[0])),"i32")) {
const orig_x=unwrapGrouped(&tree,bc_sl.params[1]);if (exactStaticType(&sem,orig_x,0)) |ox_ty| {const sh_ok=if (tree.nodeTag(x_node_inner)==.shr)
((std.mem.eql(u8,ox_ty,"u8") or std.mem.eql(u8,ox_ty,"u16")) and k_v < 31)
else
((std.mem.eql(u8,ox_ty,"u8") and k_v<=24) or (std.mem.eql(u8,ox_ty,"u16") and k_v<=16));
if (sh_ok) {const sp=nodeSpan(&tree,node);
const op_str:[]const u8=if (tree.nodeTag(x_node_inner)==.shr) ">>" else "<<";
const repl=try std.fmt.allocPrint(a,"(@as(u32, {s}) {s} {s})",.{ trimSrc(&tree,orig_x),op_str,trimSrc(&tree,s_ru) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa7.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.outer_as_type="u32",.inner_as_type="i32",.operand_type=try led.alloc.dupe(u8,ox_ty),.parent_tag=@tagName(p_tag) });
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA7_unsigned_widen_shift_bitcast_bridge",.sink_or_target_type="u32",.operand_type=try led.alloc.dupe(u8,ox_ty),.sink_kind=@tagName(p_tag) });}
n_bc += 1;continue;}}}}}}}}}if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and std.mem.eql(u8,sink.ty,as_ty)) {const sp=nodeSpan(&tree,node);const x_node=unwrapGrouped(&tree,ibc.params[0]);var direct_x=false;if (is_ic) {if (exactStaticType(&sem,x_node,0)) |xty| {if (std.mem.eql(u8,xty,as_ty) or isStrictValueSubtype(xty,as_ty)) {direct_x=true;}}}const repl=if (direct_x) try safeExprStr(a,&tree,x_node) else trimSrc(&tree,inner);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (is_ic) {n_ic += 1;} else if (is_tr) {n_tr += 1;if (g_site_ledger) |led| {const xty_s=exactStaticType(&sem,x_node,0) orelse @tagName(tree.nodeTag(x_node));
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA4_as_truncate_in_typed_sink",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,xty_s),.sink_kind=@tagName(sink.kind) });}
} else {n_bc += 1;if (g_site_ledger) |led| {const xty_s=exactStaticType(&sem,x_node,0) orelse @tagName(tree.nodeTag(x_node));
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA4_as_bitcast_in_typed_sink",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,xty_s),.sink_kind=@tagName(sink.kind) });}}
continue;}}if (safe_parent and is_ic and isAnyIntType(as_ty)) {if (exactStaticType(&sem,x_node_inner,0)) |xty| {if (std.mem.eql(u8,xty,as_ty) or isStrictValueSubtype(xty,as_ty)) {const sp_ic=nodeSpan(&tree,inner);const repl_x=try safeExprStr(a,&tree,x_node_inner);try edits.append(a,.{ .start=sp_ic.start,.end=sp_ic.end,.replacement=repl_x,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z246(sink.ty)) |alt_ty| {const bc_arg=unwrapGrouped(&tree,bc.params[0]);if (z278(tree.nodeTag(bc_arg))) |tc_op| {const bl_tc,const br_tc=tree.nodeData(bc_arg).node_and_node;const blu_tc=unwrapGrouped(&tree,bl_tc);const bru_tc=unwrapGrouped(&tree,br_tc);const max_orig=z233(sink.ty) orelse 0;const max_alt=z233(alt_ty) orelse 0;const max_both=@min(max_orig,max_alt);if (z219(&sem,bl_tc,alt_ty,sink.ty)) |x_orig| {if (z219(&sem,br_tc,alt_ty,sink.ty)) |y_orig| {const sp_tc=nodeSpan(&tree,node);const xs=try safeExprStr(a,&tree,x_orig);const ys=try safeExprStr(a,&tree,y_orig);
const repl_tc=try std.fmt.allocPrint(a,"({s} {s} {s})",.{ xs,tc_op,ys });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;} else if (isNonNegLitNode(&tree,bru_tc)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,bru_tc))) |lv_tc| {if (lv_tc<=max_both) {const sp_tc=nodeSpan(&tree,node);const xs=try safeExprStr(a,&tree,x_orig);
const repl_tc=try std.fmt.allocPrint(a,"({s} {s} {s})",.{ xs,tc_op,trimSrc(&tree,bru_tc) });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}} else if (!isAsBuiltinCallNode(&tree,bru_tc) and !isDestInferredCastBuiltin(&tree,bru_tc) and !z42(&tree,bru_tc)) {if (exactStaticType(&sem,bru_tc,0)) |r_alt_ty| {if (std.mem.eql(u8,r_alt_ty,alt_ty)) {const sp_tc=nodeSpan(&tree,node);const xs=try safeExprStr(a,&tree,x_orig);
const repl_tc=try std.fmt.allocPrint(a,"({s} {s} @as({s}, @bitCast({s})))",.{ xs,tc_op,sink.ty,trimSrc(&tree,bru_tc) });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}} else if (isNonNegLitNode(&tree,blu_tc)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,blu_tc))) |lv_tc_l| {if (lv_tc_l<=max_both) {if (z219(&sem,br_tc,alt_ty,sink.ty)) |y_orig_r| {const sp_tc=nodeSpan(&tree,node);const ys=try safeExprStr(a,&tree,y_orig_r);
const repl_tc=try std.fmt.allocPrint(a,"({s} {s} {s})",.{ trimSrc(&tree,blu_tc),tc_op,ys });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}} else if (!isAsBuiltinCallNode(&tree,blu_tc) and !isDestInferredCastBuiltin(&tree,blu_tc) and !z42(&tree,blu_tc)) {if (exactStaticType(&sem,blu_tc,0)) |l_alt_ty| {if (std.mem.eql(u8,l_alt_ty,alt_ty)) {if (z219(&sem,br_tc,alt_ty,sink.ty)) |y_orig_r| {const sp_tc=nodeSpan(&tree,node);const ys=try safeExprStr(a,&tree,y_orig_r);
const repl_tc=try std.fmt.allocPrint(a,"(@as({s}, @bitCast({s})) {s} {s})",.{ sink.ty,trimSrc(&tree,blu_tc),tc_op,ys });
try edits.append(a,.{ .start=sp_tc.start,.end=sp_tc.end,.replacement=repl_tc,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}if (sink.kind==.array_subscript_usize or sink.kind==.slice_bound_usize) {const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc1.params[0])),"isize")) {
var x_cand=unwrapGrouped(&tree,bc1.params[1]);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,x_cand)) |bc2| {
if (std.mem.eql(u8,bc2.name,"@intCast") and bc2.params.len==1) {
x_cand=unwrapGrouped(&tree,bc2.params[0]);}}if (exactStaticType(&sem,x_cand,0)) |xty| {
if (std.mem.eql(u8,xty,"u8") or std.mem.eql(u8,xty,"u16") or std.mem.eql(u8,xty,"u32") or std.mem.eql(u8,xty,"usize")) {
const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,x_cand);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FB3_subscript_bitcast_isize_peel",.sink_or_target_type="usize",.operand_type=try led.alloc.dupe(u8,xty),.sink_kind=@tagName(sink.kind) });}
n_bc += 1;continue;}}
if (try tryLowerExprToNarrowUnsigned(a,&sem,x_cand,"u8",0)) |nl_u8| {
if (nl_u8.has_runtime_type and !nl_u8.may_have_high_bits_in_wide and nl_u8.casts_saved > 0) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=stripOuterParensIfClean(nl_u8.code),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FB3_subscript_bitcast_isize_peel",.sink_or_target_type="usize",.operand_type="u8",.sink_kind=@tagName(sink.kind) });}
n_bc += 1;continue;}}}}}}}
if (std.mem.eql(u8,bc.name,"@truncate") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and isAnyIntType(sink.ty)) {const x_node=unwrapGrouped(&tree,bc.params[0]);if (exactStaticType(&sem,x_node,0)) |xty| {if (std.mem.eql(u8,xty,sink.ty)) {const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,x_node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA9_direct_truncate_same_type_sink",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,xty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}const x_tag=tree.nodeTag(x_node);
if ((std.mem.eql(u8,sink.ty,"u8") or std.mem.eql(u8,sink.ty,"u16") or std.mem.eql(u8,sink.ty,"u32")) and
!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)){var core_wrap_opt:?Ast.Node.Index=null;if (x_tag==.add_wrap or x_tag==.sub_wrap or x_tag==.mul_wrap) {core_wrap_opt=x_node;} else if (x_tag==.bit_and) {const ml_w,const mr_w=tree.nodeData(x_node).node_and_node;const mru_w=unwrapGrouped(&tree,mr_w);if (isNonNegLitNode(&tree,mru_w)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru_w))) |mv_w| {if (mv_w<=0xFFFFFFFF) {const mlu_w=unwrapGrouped(&tree,ml_w);const ml_tag=tree.nodeTag(mlu_w);if (ml_tag==.add_wrap or ml_tag==.sub_wrap or ml_tag==.mul_wrap) {core_wrap_opt=mlu_w;}}}}}if (core_wrap_opt) |cw_node| {const wlhs,const wrhs=tree.nodeData(cw_node).node_and_node;const lhs_cand=z113(&sem,wlhs);const rhs_cand=if (lhs_cand==null) z113(&sem,wrhs) else null;const nl_cw_opt=if (lhs_cand!=null) lhs_cand else rhs_cand;const peer_usz_n=if (lhs_cand!=null) wrhs else wlhs;if (nl_cw_opt) |nl_cw| {const structured_narrow=switch (tree.nodeTag(nl_cw.inner_node)) {.field_access,.array_access,.deref,.unwrap_optional,.call,.call_comma,.call_one,.call_one_comma,=> true,else=>false,};if (structured_narrow and
std.mem.eql(u8,nl_cw.wide_ty,"u64") and
(std.mem.eql(u8,nl_cw.narrow_ty,"u8") or std.mem.eql(u8,nl_cw.narrow_ty,"u16") or std.mem.eql(u8,nl_cw.narrow_ty,"u32")) and
(std.mem.eql(u8,sink.ty,nl_cw.narrow_ty) or isStrictValueSubtype(sink.ty,nl_cw.narrow_ty)) and
!z42(&tree,nl_cw.inner_node) and
!z42(&tree,peer_usz_n) and
!isAsBuiltinCallNode(&tree,nl_cw.inner_node) and
!isAsBuiltinCallNode(&tree,unwrapGrouped(&tree,peer_usz_n))){if (exactStaticType(&sem,peer_usz_n,0)) |pty_usz| {
if (std.mem.eql(u8,pty_usz,"usize")) {
const sp_cw=nodeSpan(&tree,nl_cw.as_node);try edits.append(a,.{ .start=sp_cw.start,.end=sp_cw.end,.replacement=try safeExprStr(a,&tree,nl_cw.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}
if ((std.mem.eql(u8,sink.ty,"u8") or std.mem.eql(u8,sink.ty,"u16") or std.mem.eql(u8,sink.ty,"u32")) and
z278(x_tag)!=null and
!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)){const sink_bits_b=z249(sink.ty).?;const sink_max_b=maxValueOfNarrowInt(sink.ty).?;var sh_ty_n:?Ast.Node.Index=null;if (z75(&sem,x_node,sink.ty,sink_bits_b,sink_max_b,&sh_ty_n,0)) {if (sh_ty_n) |ty_node_b| {const sp_tr_b=nodeSpan(&tree,node);const sp_x_b=nodeSpan(&tree,x_node);const sp_ty_b=nodeSpan(&tree,ty_node_b);if (sp_ty_b.start>=sp_x_b.start and sp_ty_b.end<=sp_x_b.end) {
const repl_b=try std.fmt.allocPrint(a,"{s}{s}{s}",.{
tree.source[sp_x_b.start..sp_ty_b.start],sink.ty,tree.source[sp_ty_b.end..sp_x_b.end],});try edits.append(a,.{ .start=sp_tr_b.start,.end=sp_tr_b.end,.replacement=repl_b,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}if ((x_tag==.bit_and or x_tag==.bit_or or x_tag==.bit_xor) and isUnsignedIntAtLeast2(sink.ty)) {const blhs,const brhs=tree.nodeData(x_node).node_and_node;if (z113(&sem,blhs)) |nl| {if (std.mem.eql(u8,nl.narrow_ty,sink.ty)) {const ru_b=unwrapGrouped(&tree,brhs);var mask_fits=false;if (isNonNegLitNode(&tree,ru_b)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru_b))) |lv| {if (maxValueOfNarrowInt(sink.ty)) |mv| {if (lv<=mv) mask_fits=true;}}}if (mask_fits) {const sp_as=nodeSpan(&tree,nl.as_node);const repl_y=try safeExprStr(a,&tree,nl.inner_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=repl_y,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA9_truncate_narrow_mask_peel",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,nl.narrow_ty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}}}
if ((x_tag==.@"if" or x_tag==.if_simple) and isUnsignedIntAtLeast2(sink.ty)) {
if (tree.fullIf(x_node)) |fi| {if (fi.ast.else_expr.unwrap()) |else_n| {const tu=unwrapGrouped(&tree,fi.ast.then_expr);const eu=unwrapGrouped(&tree,else_n);if (z113(&sem,else_n)) |el| {if (std.mem.eql(u8,el.narrow_ty,sink.ty) and isNonNegLitNode(&tree,tu)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,tu))) |lv| {if (maxValueOfNarrowInt(sink.ty)) |mv| {if (lv<=mv) {const sp_el=nodeSpan(&tree,el.as_node);try edits.append(a,.{ .start=sp_el.start,.end=sp_el.end,.replacement=try safeExprStr(a,&tree,el.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA9_truncate_if_branch_peel",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,el.narrow_ty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}}}}if (z113(&sem,fi.ast.then_expr)) |tl| {if (std.mem.eql(u8,tl.narrow_ty,sink.ty) and isNonNegLitNode(&tree,eu)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,eu))) |lv| {if (maxValueOfNarrowInt(sink.ty)) |mv| {if (lv<=mv) {const sp_tl=nodeSpan(&tree,tl.as_node);try edits.append(a,.{ .start=sp_tl.start,.end=sp_tl.end,.replacement=try safeExprStr(a,&tree,tl.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA9_truncate_if_branch_peel",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,tl.narrow_ty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}}}}}}}
if ((x_tag==.add_wrap or x_tag==.sub_wrap or x_tag==.mul_wrap or x_tag==.bit_and or x_tag==.bit_or or x_tag==.bit_xor) and (std.mem.eql(u8,sink.ty,"u8") or std.mem.eql(u8,sink.ty,"u16"))) {
const blhs,const brhs=tree.nodeData(x_node).node_and_node;const lu_b=unwrapGrouped(&tree,blhs);const ru_b=unwrapGrouped(&tree,brhs);var cand_as_tr:?Ast.Node.Index=null;var peer_lit:?Ast.Node.Index=null;if (isNonNegLitNode(&tree,lu_b)) {cand_as_tr=ru_b;peer_lit=lu_b;} else if (isNonNegLitNode(&tree,ru_b)) {cand_as_tr=lu_b;peer_lit=ru_b;}if (cand_as_tr!=null and peer_lit!=null) {if (parseNonNegIntOrCharLit(trimSrc(&tree,peer_lit.?))) |plv| {if (maxValueOfNarrowInt(sink.ty)) |smv| {if (plv<=smv) {var b_at:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_at,cand_as_tr.?)) |bc_at| {
if (std.mem.eql(u8,bc_at.name,"@as") and bc_at.params.len==2) {
const mid_u=sem.canonType(trimSrc(&tree,bc_at.params[0]));if (isUnsignedIntAtLeast2(mid_u) and isStrictValueSubtype(sink.ty,mid_u)) {const tr_in=unwrapGrouped(&tree,bc_at.params[1]);var b_tr2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr2,tr_in)) |bc_tr2| {
if (std.mem.eql(u8,bc_tr2.name,"@truncate") and bc_tr2.params.len==1) {
const y_inner=unwrapGrouped(&tree,bc_tr2.params[0]);if (exactStaticType(&sem,y_inner,0)) |yty| {if (isUnsignedIntAtLeast2(yty) and (std.mem.eql(u8,yty,mid_u) or isStrictValueSubtype(mid_u,yty))) {const sp_at=nodeSpan(&tree,cand_as_tr.?);const repl_y=try safeExprStr(a,&tree,y_inner);try edits.append(a,.{ .start=sp_at.start,.end=sp_at.end,.replacement=repl_y,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA23_modular_truncate_ring_homomorphism",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,yty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}}}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@truncate") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and isAnyIntType(sink.ty)) {const x_node=unwrapGrouped(&tree,bc.params[0]);if (exactStaticType(&sem,x_node,0)) |xty| {if (std.mem.eql(u8,xty,sink.ty)) {const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,x_node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA9a_direct_truncate_same_type",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,xty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}}
if (sink.kind!=.outer_as_branch and (std.mem.eql(u8,sink.ty,"u8") or std.mem.eql(u8,sink.ty,"u16") or std.mem.eql(u8,sink.ty,"u32"))) {
const x_node=unwrapGrouped(&tree,bc.params[0]);var already_same_ty=false;if (exactStaticType(&sem,x_node,0)) |xty| {if (std.mem.eql(u8,xty,sink.ty)) already_same_ty=true;}if (!already_same_ty) {if (try tryLowerExprToNarrowUnsigned(a,&sem,x_node,sink.ty,0)) |nl_res| {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=stripOuterParensIfClean(nl_res.code),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA10_lowered_narrow_truncate_sink",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,sink.ty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
if (z60(&sem,ni)) |sink| {
const exp_i_nar:?[]const u8=if (std.mem.eql(u8,sink.ty,"u8")) "i8"
else if (std.mem.eql(u8,sink.ty,"u16")) "i16"
else if (std.mem.eql(u8,sink.ty,"u32")) "i32"
else null;if (sink.kind!=.outer_as_branch and exp_i_nar!=null) {const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc1.params[0])),exp_i_nar.?)) {
const p2=unwrapGrouped(&tree,bc1.params[1]);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {
if (std.mem.eql(u8,bc2.name,"@truncate") and bc2.params.len==1) {
const expr_n=unwrapGrouped(&tree,bc2.params[0]);if (try tryLowerExprToNarrowUnsigned(a,&sem,expr_n,sink.ty,0)) |nl_res| {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=stripOuterParensIfClean(nl_res.code),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA10_signed_truncate_bitcast_to_narrow_unsigned",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,sink.ty),.sink_kind=@tagName(sink.kind) });}
n_bc += 1;continue;}
if (std.mem.eql(u8,sink.ty,"u8") or std.mem.eql(u8,sink.ty,"u16")) {
if (try z276(a,&sem,node,expr_n,sink.ty)) |repl_sub| {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl_sub,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}if (try z274(a,&sem,expr_n)) |sum_u32| {const sp=nodeSpan(&tree,node);
const repl_wa=try std.fmt.allocPrint(a,"@truncate({s})",.{sum_u32});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl_wa,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const as_ty_b=sem.canonType(trimSrc(&tree,bc.params[0]));
if (std.mem.eql(u8,as_ty_b,"usize")) {
if (z220(&sem,bc.params[1])) |k_neg_as| {const sp_nas=nodeSpan(&tree,node);
const repl_nas=try std.fmt.allocPrint(a,"(~@as(usize, {d}))",.{k_neg_as});
try edits.append(a,.{ .start=sp_nas.start,.end=sp_nas.end,.replacement=repl_nas,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}
if (std.mem.eql(u8,as_ty_b,"u32")) {
const p1_b=unwrapGrouped(&tree,bc.params[1]);var b_bc2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bc2,p1_b)) |bc_inner| {
if (std.mem.eql(u8,bc_inner.name,"@bitCast") and bc_inner.params.len==1) {
const outer_as_b=z247(&tree,sem.parents,ni);const p_bin_b=sem.parents[outer_as_b];if (p_bin_b!=0) {const ptag_b=tree.nodeTag(@enumFromInt(p_bin_b));if (ptag_b==.bit_or or ptag_b==.bit_xor or ptag_b==.bit_and or ptag_b==.add_wrap or ptag_b==.sub_wrap or isComparisonTagV29(ptag_b)) {const bl_b,const br_b=tree.nodeData(@enumFromInt(p_bin_b)).node_and_node;const peer_b=unwrapGrouped(&tree,if (@intFromEnum(bl_b)==outer_as_b) br_b else bl_b);if (!isAsBuiltinCallNode(&tree,peer_b) and !isDestInferredCastBuiltin(&tree,peer_b) and !z42(&tree,peer_b)) {if (exactStaticType(&sem,peer_b,0)) |pty_b| {
if (std.mem.eql(u8,pty_b,"u32") or std.mem.eql(u8,pty_b,"u64") or std.mem.eql(u8,pty_b,"usize")) {
const sub_expr_b=unwrapGrouped(&tree,bc_inner.params[0]);
const cand_nar_b=[_][]const u8{ "u8","u16" };
var matched_b=false;for (cand_nar_b) |nar_ty_b| {if (try z277(a,&sem,node,sub_expr_b,nar_ty_b)) |repl_b| {const sp_b=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp_b.start,.end=sp_b.end,.replacement=repl_b,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;matched_b=true;break;}if (try z276(a,&sem,node,sub_expr_b,nar_ty_b)) |repl_b2| {const sp_b=nodeSpan(&tree,node);
const wrapped_b2=try std.fmt.allocPrint(a,"({s})",.{repl_b2});
try edits.append(a,.{ .start=sp_b.start,.end=sp_b.end,.replacement=wrapped_b2,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;matched_b=true;break;}}if (matched_b) continue;}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@truncate") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
if (z60(&sem,ni)) |tsink| {
if (tsink.kind!=.outer_as_branch and (std.mem.eql(u8,tsink.ty,"u8") or std.mem.eql(u8,tsink.ty,"u16") or std.mem.eql(u8,tsink.ty,"u32"))) {
const p1_tr=unwrapGrouped(&tree,bc.params[0]);if (tree.nodeTag(p1_tr)==.bit_and) {const alhs,const arhs=tree.nodeData(p1_tr).node_and_node;const alu=unwrapGrouped(&tree,alhs);const aru=unwrapGrouped(&tree,arhs);if (tree.nodeTag(alu)==.shr and isNonNegLitNode(&tree,aru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,aru))) |mask_v| {if (mask_v<=0xFFFFFFFF) {const sh_l,const sh_r=tree.nodeData(alu).node_and_node;const sh_lu=unwrapGrouped(&tree,sh_l);const sh_ru=unwrapGrouped(&tree,sh_r);var b_asz:[2]Ast.Node.Index=undefined;var b_ic:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_asz,sh_lu)) |bc_asz| {if (z283(&tree,&b_ic,sh_ru)) |bc_ic| {
if (std.mem.eql(u8,bc_asz.name,"@as") and bc_asz.params.len==2 and
std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_asz.params[0])),"usize") and
std.mem.eql(u8,bc_ic.name,"@intCast") and bc_ic.params.len==1){
const x_u32=unwrapGrouped(&tree,bc_asz.params[1]);const ic_arg=unwrapGrouped(&tree,bc_ic.params[0]);if (!isDestInferredCastBuiltin(&tree,x_u32) and !z42(&tree,x_u32)) {if (exactStaticType(&sem,x_u32,0)) |x_ty| {
if (std.mem.eql(u8,x_ty,"u32") and tree.nodeTag(ic_arg)==.mul_wrap) {
const ml,const mr=tree.nodeData(ic_arg).node_and_node;const mlu=unwrapGrouped(&tree,ml);const mru=unwrapGrouped(&tree,mr);if (isNonNegLitNode(&tree,mru) and (parseNonNegIntOrCharLit(trimSrc(&tree,mru)) orelse 99)==8 and
z156(&sem,mlu,4)){const sp_as=nodeSpan(&tree,sh_lu);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,x_u32),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}}
if ((std.mem.eql(u8,tsink.ty,"u8") or std.mem.eql(u8,tsink.ty,"u16")) and tree.nodeTag(aru)==.sub_wrap) {
const sl,const sr=tree.nodeData(aru).node_and_node;const sru=unwrapGrouped(&tree,sr);if (isNonNegLitNode(&tree,sru) and (parseNonNegIntOrCharLit(trimSrc(&tree,sru)) orelse 0)==1) {if (z113(&sem,sl)) |nl_w| {if (std.mem.eql(u8,nl_w.narrow_ty,tsink.ty) and isUnsignedIntAtLeast2(nl_w.wide_ty) and
!isAsBuiltinCallNode(&tree,alu) and !isDestInferredCastBuiltin(&tree,alu)){if (exactStaticType(&sem,alu,0)) |lty_w| {if (std.mem.eql(u8,lty_w,nl_w.wide_ty)) {const sp_as=nodeSpan(&tree,nl_w.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,nl_w.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}
if ((std.mem.eql(u8,tsink.ty,"u8") or std.mem.eql(u8,tsink.ty,"u16")) and tree.nodeTag(alu)==.sub_wrap and isNonNegLitNode(&tree,aru)) {
const max_s=maxValueOfNarrowInt(tsink.ty) orelse 0;if (parseNonNegIntOrCharLit(trimSrc(&tree,aru))) |m_outer| {if (m_outer<=max_s) {const sl,const sr=tree.nodeData(alu).node_and_node;const slu=unwrapGrouped(&tree,sl);const sru=unwrapGrouped(&tree,sr);if (isNonNegLitNode(&tree,slu) and tree.nodeTag(sru)==.bit_and) {if (parseNonNegIntOrCharLit(trimSrc(&tree,slu))) |k1_v| {const il,const ir=tree.nodeData(sru).node_and_node;const iru=unwrapGrouped(&tree,ir);if (isNonNegLitNode(&tree,iru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,iru))) |m_inner| {if (z113(&sem,il)) |nl_in| {const max_nar=maxValueOfNarrowInt(nl_in.narrow_ty) orelse 0;if (isUnsignedIntAtLeast2(nl_in.wide_ty) and max_nar>=max_s and k1_v<=max_nar and m_inner<=max_nar) {const sp_as=nodeSpan(&tree,nl_in.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,nl_in.inner_node),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@divExact") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const de_num=unwrapGrouped(&tree,bc.params[0]);const de_den=unwrapGrouped(&tree,bc.params[1]);if (!z42(&tree,de_num)) {if (exactStaticType(&sem,de_num,0)) |de_ty| {if (isAnyIntType(de_ty)) {var b_sz:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sz,de_den)) |bc_sz| {
if (std.mem.eql(u8,bc_sz.name,"@sizeOf") and bc_sz.params.len==1) {
const sz_arg_ty=sem.canonType(trimSrc(&tree,bc_sz.params[0]));
if (std.mem.eql(u8,sz_arg_ty,"u8") or std.mem.eql(u8,sz_arg_ty,"i8")) {
const sp_de=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp_de.start,.end=sp_de.end,.replacement=try safeExprStr(a,&tree,de_num),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const orig_ty_inv=sem.canonType(trimSrc(&tree,bc.params[0]));const in_bc1=unwrapGrouped(&tree,bc.params[1]);var b_i1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_i1,in_bc1)) |bc_i1| {
if (std.mem.eql(u8,bc_i1.name,"@bitCast") and bc_i1.params.len==1) {
const in_as2=unwrapGrouped(&tree,bc_i1.params[0]);var b_i2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_i2,in_as2)) |bc_i2| {
if (std.mem.eql(u8,bc_i2.name,"@as") and bc_i2.params.len==2) {
const mid_ty_inv=sem.canonType(trimSrc(&tree,bc_i2.params[0]));const in_op2=unwrapGrouped(&tree,bc_i2.params[1]);if (z169(orig_ty_inv,mid_ty_inv)) {var b_i3:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_i3,in_op2)) |bc_i3| {
if (std.mem.eql(u8,bc_i3.name,"@bitCast") and bc_i3.params.len==1) {
const x_orig=unwrapGrouped(&tree,bc_i3.params[0]);if (!z42(&tree,x_orig)) {if (exactStaticType(&sem,x_orig,0)) |x_oty| {if (std.mem.eql(u8,x_oty,orig_ty_inv)) {const sp_inv=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp_inv.start,.end=sp_inv.end,.replacement=try safeExprStr(a,&tree,x_orig),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}
if (std.mem.eql(u8,bc_i3.name,"@truncate") and bc_i3.params.len==1) {
if (z249(orig_ty_inv)) |w_usub| {if (w_usub<=32) {const tr_in_as=unwrapGrouped(&tree,bc_i3.params[0]);var b_i4:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_i4,tr_in_as)) |bc_i4| {
if (std.mem.eql(u8,bc_i4.name,"@as") and bc_i4.params.len==2) {
const alt_wide=sem.canonType(trimSrc(&tree,bc_i4.params[0]));
const orig_wide:?[]const u8=if (std.mem.eql(u8,alt_wide,"isize"))
"usize"
else if (std.mem.eql(u8,alt_wide,"i64"))
"u64"
else
null;if (orig_wide) |ow_ty| {const in_bc4=unwrapGrouped(&tree,bc_i4.params[1]);var b_i5:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_i5,in_bc4)) |bc_i5| {
if (std.mem.eql(u8,bc_i5.name,"@bitCast") and bc_i5.params.len==1) {
const x_ow=unwrapGrouped(&tree,bc_i5.params[0]);if (!z42(&tree,x_ow)) {if (exactStaticType(&sem,x_ow,0)) |x_ow_ty| {if (std.mem.eql(u8,x_ow_ty,ow_ty)) {const sp_trw=nodeSpan(&tree,node);const xs_ow=try safeExprStr(a,&tree,x_ow);
const repl_trw=try std.fmt.allocPrint(a,"@as({s}, @truncate({s}))",.{ orig_ty_inv,xs_ow });
try edits.append(a,.{ .start=sp_trw.start,.end=sp_trw.end,.replacement=repl_trw,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}}}if (z249(orig_ty_inv)) |w_neg_u| {if (z169(orig_ty_inv,mid_ty_inv) and tree.nodeTag(in_op2)==.negation) {const neg_sub=unwrapGrouped(&tree,tree.nodeData(in_op2).node);if (isNonNegLitNode(&tree,neg_sub)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,neg_sub))) |neg_lv| {const max_mag:u128=@as(u128,1) << @intCast(w_neg_u - 1);if (neg_lv>=1 and neg_lv<=max_mag) {const two_w:u128=@as(u128,1) << @intCast(w_neg_u);const c_val:u64=@truncate(two_w - neg_lv);const outer_neg=z247(&tree,sem.parents,ni);const p_neg=sem.parents[outer_neg];var fold_full=false;if (p_neg!=0) {const p_neg_n:Ast.Node.Index=@enumFromInt(p_neg);const p_neg_tag=tree.nodeTag(p_neg_n);if (p_neg_tag==.div or p_neg_tag==.mod or p_neg_tag==.bit_and or p_neg_tag==.bit_or or p_neg_tag==.bit_xor) {const nl_b,const nr_b=tree.nodeData(p_neg_n).node_and_node;const peer_neg=unwrapGrouped(&tree,if (@intFromEnum(nl_b)==outer_neg) nr_b else nl_b);if (isNonNegLitNode(&tree,peer_neg)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,peer_neg))) |plv| {
const div_ok=(p_neg_tag!=.div and p_neg_tag!=.mod) or (plv>=1 and @intFromEnum(nl_b)==outer_neg);if (div_ok and plv<=(two_w - 1)) {if (z60(&sem,p_neg)) |p_sink| {if (p_sink.kind!=.outer_as_branch and std.mem.eql(u8,p_sink.ty,orig_ty_inv)) {fold_full=true;}}}}}}}if (fold_full) {const sp_nf=nodeSpan(&tree,node);
const repl_nf=try std.fmt.allocPrint(a,"0x{x}",.{c_val});
try edits.append(a,.{ .start=sp_nf.start,.end=sp_nf.end,.replacement=repl_nf,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;} else {const sp_ni=nodeSpan(&tree,bc.params[1]);
const repl_ni=try std.fmt.allocPrint(a,"0x{x}",.{c_val});
try edits.append(a,.{ .start=sp_ni.start,.end=sp_ni.end,.replacement=repl_ni,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const outer_bc_c=z247(&tree,sem.parents,ni);const p_bc_c=sem.parents[outer_bc_c];const parent_is_as_c=if (p_bc_c!=0) isAsBuiltinCallNode(&tree,@enumFromInt(p_bc_c)) else false;if (!parent_is_as_c) {if (z60(&sem,ni)) |sink_bc_c| {if (sink_bc_c.kind!=.outer_as_branch) {const bc_arg_c=unwrapGrouped(&tree,bc.params[0]);var b_as_c:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_as_c,bc_arg_c)) |bc_as_c| {
if (std.mem.eql(u8,bc_as_c.name,"@as") and bc_as_c.params.len==2) {
const mid_ty_c=sem.canonType(trimSrc(&tree,bc_as_c.params[0]));if (z169(sink_bc_c.ty,mid_ty_c)) {const inner_op_c=unwrapGrouped(&tree,bc_as_c.params[1]);var b_in_c:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_in_c,inner_op_c)) |bc_in_c| {
if (std.mem.eql(u8,bc_in_c.name,"@bitCast") and bc_in_c.params.len==1) {
const x_c=unwrapGrouped(&tree,bc_in_c.params[0]);if (!z42(&tree,x_c)) {if (exactStaticType(&sem,x_c,0)) |x_cty| {if (std.mem.eql(u8,x_cty,sink_bc_c.ty)) {const sp_bcc=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp_bcc.start,.end=sp_bcc.end,.replacement=try safeExprStr(a,&tree,x_c),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}
if (std.mem.eql(u8,bc_in_c.name,"@truncate") and bc_in_c.params.len==1 and
(std.mem.eql(u8,sink_bc_c.ty,"i32") or std.mem.eql(u8,sink_bc_c.ty,"i64"))){
const sz_cand=unwrapGrouped(&tree,bc_in_c.params[0]);var b_szc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_szc,sz_cand)) |bc_szc| {const bounded_sz_ok=z205(&sem,bc_szc.params[0]) or
(if (z234(&sem,bc_szc.params[0])) |mbsz| (mbsz>=1 and mbsz<=0x7FFF_FFFF) else false);
if (std.mem.eql(u8,bc_szc.name,"@sizeOf") and bc_szc.params.len==1 and bounded_sz_ok) {
const sp_szf=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp_szf.start,.end=sp_szf.end,.replacement=trimSrc(&tree,sz_cand),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const outer_as_ty_z=sem.canonType(trimSrc(&tree,bc.params[0]));
if (std.mem.eql(u8,outer_as_ty_z,"i32") or std.mem.eql(u8,outer_as_ty_z,"i64")) {
if (z229(&sem,bc.params[1])) |mz| {if (std.mem.eql(u8,mz.x_signed_ty,outer_as_ty_z)) {const sp_mz=nodeSpan(&tree,node);const xs_mz=try safeExprStr(a,&tree,mz.x_node);
const repl_mz=try std.fmt.allocPrint(a,"({s} & {s})",.{ xs_mz,mz.mask_hex });
try edits.append(a,.{ .start=sp_mz.start,.end=sp_mz.end,.replacement=repl_mz,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}if (z229(&sem,node)) |mz_d| {const outer_mzd=z247(&tree,sem.parents,ni);const p_mzd=sem.parents[outer_mzd];const parent_is_as_mzd=if (p_mzd!=0) isAsBuiltinCallNode(&tree,@enumFromInt(p_mzd)) else false;if (!parent_is_as_mzd) {var anchored_signed_w=false;if (z60(&sem,ni)) |sink_mzd| {if (sink_mzd.kind!=.outer_as_branch and std.mem.eql(u8,sink_mzd.ty,mz_d.x_signed_ty)) {anchored_signed_w=true;}}if (!anchored_signed_w and p_mzd!=0) {const pn_mzd:Ast.Node.Index=@enumFromInt(p_mzd);const pt_mzd=tree.nodeTag(pn_mzd);switch (pt_mzd) {.add,.sub,.add_wrap,.sub_wrap,.mul_wrap,.bit_and,.bit_or,.bit_xor,.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,=> {const bl_m,const br_m=tree.nodeData(pn_mzd).node_and_node;const peer_m=unwrapGrouped(&tree,if (@intFromEnum(bl_m)==outer_mzd) br_m else bl_m);if (!isNonNegLitNode(&tree,peer_m) and tree.nodeTag(peer_m)!=.negation and !z42(&tree,peer_m)) {if (exactStaticType(&sem,peer_m,0)) |pty_m| {if (std.mem.eql(u8,pty_m,mz_d.x_signed_ty)) {anchored_signed_w=true;}}}
},else=>{},}}if (anchored_signed_w) {const sp_mzd=nodeSpan(&tree,node);const xs_mzd=try safeExprStr(a,&tree,mz_d.x_node);
const repl_mzd=try std.fmt.allocPrint(a,"({s} & {s})",.{ xs_mzd,mz_d.mask_hex });
try edits.append(a,.{ .start=sp_mzd.start,.end=sp_mzd.end,.replacement=repl_mzd,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const sub_u_b=sem.canonType(trimSrc(&tree,bc.params[0]));if (z249(sub_u_b)) |w_sub_b| {if (w_sub_b>=1 and w_sub_b<=31) {const tr_cand_b=unwrapGrouped(&tree,bc.params[1]);var b_trb:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_trb,tr_cand_b)) |bc_trb| {
if (std.mem.eql(u8,bc_trb.name,"@truncate") and bc_trb.params.len==1) {
const outer_sub_b=z247(&tree,sem.parents,ni);const p_sub_b=sem.parents[outer_sub_b];const parent_is_cast_b=if (p_sub_b!=0)
(isAsBuiltinCallNode(&tree,@enumFromInt(p_sub_b)) or isDestInferredCastBuiltin(&tree,@enumFromInt(p_sub_b)))
else
false;if (!parent_is_cast_b) {if (z60(&sem,ni)) |sink_b| {if (sink_b.kind!=.outer_as_branch and isUnsignedIntAtLeast2(sink_b.ty)) {if (z242(sink_b.ty)) |min_sink_wb| {const x_trb=unwrapGrouped(&tree,bc_trb.params[0]);if (!z42(&tree,x_trb) and !isAsBuiltinCallNode(&tree,x_trb) and !isDestInferredCastBuiltin(&tree,x_trb)) {if (exactStaticType(&sem,x_trb,0)) |src_ub| {if (z249(src_ub)) |w_src_b| {const non_byte_sub=(w_sub_b!=8 and w_sub_b!=16);if (w_src_b>=2 and w_sub_b < min_sink_wb and w_sub_b < w_src_b and
(non_byte_sub or w_src_b < min_sink_wb)){const mask_b:u64=(@as(u64,1) << @intCast(w_sub_b)) - 1;const xs_b=try safeExprStr(a,&tree,x_trb);const sp_b=nodeSpan(&tree,node);if (w_src_b<=min_sink_wb) {
const repl_b=try std.fmt.allocPrint(a,"{s} & 0x{x}",.{ xs_b,mask_b });
try edits.append(a,.{ .start=sp_b.start,.end=sp_b.end,.replacement=repl_b,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;
} else if (!std.mem.eql(u8,sink_b.ty,"usize")) {
const repl_b=try std.fmt.allocPrint(a,"@truncate({s} & 0x{x})",.{ xs_b,mask_b });
try edits.append(a,.{ .start=sp_b.start,.end=sp_b.end,.replacement=repl_b,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const wide_u_c=sem.canonType(trimSrc(&tree,bc.params[0]));if (z249(wide_u_c)) |w_wide_c| {if (w_wide_c>=2) {const in1_c=unwrapGrouped(&tree,bc.params[1]);var b_sub_c:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sub_c,in1_c)) |bc_sub_c| {
if (std.mem.eql(u8,bc_sub_c.name,"@as") and bc_sub_c.params.len==2) {
const sub_u_c=sem.canonType(trimSrc(&tree,bc_sub_c.params[0]));if (z249(sub_u_c)) |w_sub_c| {if (w_sub_c>=1 and w_sub_c<=32 and w_sub_c < w_wide_c) {const in2_c=unwrapGrouped(&tree,bc_sub_c.params[1]);var b_tr_c:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr_c,in2_c)) |bc_tr_c| {
if (std.mem.eql(u8,bc_tr_c.name,"@truncate") and bc_tr_c.params.len==1) {
const x_tr_c=unwrapGrouped(&tree,bc_tr_c.params[0]);if (!z42(&tree,x_tr_c) and !isAsBuiltinCallNode(&tree,x_tr_c) and !isDestInferredCastBuiltin(&tree,x_tr_c)) {if (exactStaticType(&sem,x_tr_c,0)) |src_u_c| {if (z249(src_u_c)) |w_src_c| {if (w_src_c>=2 and w_sub_c < w_src_c and w_wide_c<=w_src_c) {const mask_c:u64=(@as(u64,1) << @intCast(w_sub_c)) - 1;const xs_c=try safeExprStr(a,&tree,x_tr_c);const sp_c=nodeSpan(&tree,node);const repl_c=if (w_wide_c==w_src_c)
try std.fmt.allocPrint(a,"({s} & 0x{x})",.{ xs_c,mask_c })
else
try std.fmt.allocPrint(a,"@as({s}, @truncate({s} & 0x{x}))",.{ wide_u_c,xs_c,mask_c });
try edits.append(a,.{ .start=sp_c.start,.end=sp_c.end,.replacement=repl_c,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const as_ty_b=sem.canonType(trimSrc(&tree,bc.params[0]));if (isUnsignedIntAtLeast2(as_ty_b)) {if (isDirectAsTruncateToType(&sem,node,as_ty_b)) |at_b| {if (z60(&sem,ni)) |sink_b| {if (sink_b.kind!=.outer_as_branch and std.mem.eql(u8,sink_b.ty,at_b.wide_ty)) {if (maxValueOfNarrowInt(as_ty_b)) |max_nb| {if (z215(&sem,at_b.x_inner,max_nb)) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=try safeExprStr(a,&tree,at_b.x_inner),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const sub_u63=sem.canonType(trimSrc(&tree,bc.params[0]));if (z249(sub_u63)) |w_sub63| {if (w_sub63>=1 and w_sub63<=32) {const tr_c63=unwrapGrouped(&tree,bc.params[1]);var b_tr63:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr63,tr_c63)) |bc_tr63| {
if (std.mem.eql(u8,bc_tr63.name,"@truncate") and bc_tr63.params.len==1) {
const outer63=z247(&tree,sem.parents,ni);const p63=sem.parents[outer63];const parent_is_cast63=if (p63!=0)
(isAsBuiltinCallNode(&tree,@enumFromInt(p63)) or isDestInferredCastBuiltin(&tree,@enumFromInt(p63)))
else
false;if (!parent_is_cast63) {const x63=unwrapGrouped(&tree,bc_tr63.params[0]);if (!z42(&tree,x63) and !isAsBuiltinCallNode(&tree,x63) and !isDestInferredCastBuiltin(&tree,x63)) {if (exactStaticType(&sem,x63,0)) |src_u63| {
if (std.mem.eql(u8,src_u63,"usize") and w_sub63<=16 and isSideEffectFreeNonVolatileArithV32(&sem,x63)) {
if (z61(&sem,ni)) |sink_if_usz| {if (z249(sink_if_usz)) |w_sink_usz| {if (w_sub63 < w_sink_usz and w_sink_usz<=32) {const mask_usz:u64=(@as(u64,1) << @intCast(w_sub63)) - 1;const xs_usz=try safeExprStr(a,&tree,x63);const sp_usz=nodeSpan(&tree,node);
const repl_usz=try std.fmt.allocPrint(a,"@truncate({s} & 0x{x})",.{ xs_usz,mask_usz });
try edits.append(a,.{ .start=sp_usz.start,.end=sp_usz.end,.replacement=repl_usz,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}if (z249(src_u63)) |w_src63| {if (w_src63>=2 and w_sub63 < w_src63) {const mask63:u64=(@as(u64,1) << @intCast(w_sub63)) - 1;const xs63=try safeExprStr(a,&tree,x63);const sp63=nodeSpan(&tree,node);if (z173(&sem,x63)) {if (z61(&sem,ni)) |sink_ext63| {if (w_sub63<=16 and std.mem.eql(u8,sink_ext63,src_u63)) {
const repl63e=try std.fmt.allocPrint(a,"{s} & 0x{x}",.{ xs63,mask63 });
try edits.append(a,.{ .start=sp63.start,.end=sp63.end,.replacement=repl63e,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}if (z249(sink_ext63)) |w_sink63| {if (w_sub63 < w_sink63 and w_sink63 < w_src63) {
const repl63m=try std.fmt.allocPrint(a,"@truncate({s} & 0x{x})",.{ xs63,mask63 });
try edits.append(a,.{ .start=sp63.start,.end=sp63.end,.replacement=repl63m,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}if (tree.nodeTag(x63)==.identifier and p63!=0) {if (tree.fullVarDecl(@enumFromInt(p63))) |vd63| {if (tree.tokenTag(vd63.ast.mut_token)==.keyword_const) {if (z60(&sem,ni)) |sink63| {if (sink63.kind==.var_decl_typed and std.mem.eql(u8,sink63.ty,src_u63)) {
const repl63=try std.fmt.allocPrint(a,"{s} & 0x{x}",.{ xs63,mask63 });
try edits.append(a,.{ .start=sp63.start,.end=sp63.end,.replacement=repl63,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}if (w_sub63<=31 and w_sub63!=8 and w_sub63!=16 and w_src63<=32 and p63!=0) {const pn63:Ast.Node.Index=@enumFromInt(p63);const pt63=tree.nodeTag(pn63);switch (pt63) {.add,.add_wrap,.sub,.sub_wrap,.bit_and,.bit_or,.bit_xor=>{const bl63,const br63=tree.nodeData(pn63).node_and_node;const peer63=unwrapGrouped(&tree,if (@intFromEnum(bl63)==outer63) br63 else bl63);if (!isNonNegLitNode(&tree,peer63) and !isAsBuiltinCallNode(&tree,peer63) and !isDestInferredCastBuiltin(&tree,peer63) and !z42(&tree,peer63)) {if (exactStaticType(&sem,peer63,0)) |pty63| {if (std.mem.eql(u8,pty63,src_u63)) {
const repl63p=try std.fmt.allocPrint(a,"({s} & 0x{x})",.{ xs63,mask63 });
try edits.append(a,.{ .start=sp63.start,.end=sp63.end,.replacement=repl63p,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}},else=>{},}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const outer_w80=z247(&tree,sem.parents,ni);const p_w80=sem.parents[outer_w80];const parent_is_as_w80=if (p_w80!=0) isAsBuiltinCallNode(&tree,@enumFromInt(p_w80)) else false;if (!parent_is_as_w80) {if (z61(&sem,ni)) |sink_v31| {const arg_v31=unwrapGrouped(&tree,bc.params[0]);
if (sink_v31.len>=2 and sink_v31[0]=='i' and tree.nodeTag(arg_v31)==.mod) {
if (z246(sink_v31)) |alt_u32| {if (z249(alt_u32)) |w_mod32| {const ml_m32,const mr_m32=tree.nodeData(arg_v31).node_and_node;const mru_m32=unwrapGrouped(&tree,mr_m32);if (isNonNegLitNode(&tree,mru_m32)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru_m32))) |pow2_v32| {const max_p32:u128=(@as(u128,1) << @intCast(w_mod32 - 1));if (pow2_v32>=2 and pow2_v32<=max_p32 and (pow2_v32 & (pow2_v32 - 1))==0) {if (z219(&sem,ml_m32,alt_u32,sink_v31)) |x_sig32| {if (!z42(&tree,x_sig32)) {const xs_m32=try safeExprStr(a,&tree,x_sig32);const sp_m32=nodeSpan(&tree,node);
const repl_m32=try std.fmt.allocPrint(a,"({s} & {d})",.{ xs_m32,pow2_v32 - 1 });
try edits.append(a,.{ .start=sp_m32.start,.end=sp_m32.end,.replacement=repl_m32,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}
if (std.mem.eql(u8,sink_v31,"usize")) {
if (z220(&sem,node)) |k_neg| {const sp_neg=nodeSpan(&tree,node);
const repl_neg=try std.fmt.allocPrint(a,"~@as(usize, {d})",.{k_neg});
try edits.append(a,.{ .start=sp_neg.start,.end=sp_neg.end,.replacement=repl_neg,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}
if (std.mem.eql(u8,sink_v31,"u32") or std.mem.eql(u8,sink_v31,"u64") or std.mem.eql(u8,sink_v31,"usize")) {
const cand_nar_v31=[_][]const u8{ "u8","u16" };
var matched_v31=false;if (z59(&sem,ni)!=null) {for (cand_nar_v31) |nty_v31| {if (try z276(a,&sem,node,arg_v31,nty_v31)) |repl_s31| {const sp_s31=nodeSpan(&tree,node);
const w_s31=try std.fmt.allocPrint(a,"({s})",.{repl_s31});
try edits.append(a,.{ .start=sp_s31.start,.end=sp_s31.end,.replacement=w_s31,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;matched_v31=true;break;}}}if (matched_v31) continue;
if (std.mem.eql(u8,sink_v31,"u32") and tree.nodeTag(arg_v31)==.add) {
const add_l31,const add_r31=tree.nodeData(arg_v31).node_and_node;const add_lu31=unwrapGrouped(&tree,add_l31);const add_ru31=unwrapGrouped(&tree,add_r31);if (tree.nodeTag(add_lu31)==.sub and !isDestInferredCastBuiltin(&tree,add_ru31) and !z42(&tree,add_ru31)) {if (exactStaticType(&sem,add_ru31,0)) |cty_31| {if (z160(cty_31)) {for (cand_nar_v31) |nty_v31| {if (try z276(a,&sem,node,add_lu31,nty_v31)) |sub_s31| {const cs_31=try safeExprStr(a,&tree,add_ru31);const sp_s31=nodeSpan(&tree,node);
const repl_sa31=try std.fmt.allocPrint(a,"(@as(u32, {s}) + {s})",.{ sub_s31,cs_31 });
try edits.append(a,.{ .start=sp_s31.start,.end=sp_s31.end,.replacement=repl_sa31,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;matched_v31=true;break;}}}}}}if (matched_v31) continue;}
if (std.mem.eql(u8,sink_v31,"i32") or std.mem.eql(u8,sink_v31,"i64")) {
if (tree.nodeTag(arg_v31)==.bit_xor) {const xl31,const xr31=tree.nodeData(arg_v31).node_and_node;const xlu31=unwrapGrouped(&tree,xl31);const xru31=unwrapGrouped(&tree,xr31);if (z173(&sem,xlu31) and tree.nodeTag(xru31)==.bit_and) {if (exactStaticType(&sem,xlu31,0)) |xty31| {if (z160(xty31)) {const max_x31=maxValueOfNarrowInt(xty31).?;const al31,const ar31=tree.nodeData(xru31).node_and_node;const alu31=unwrapGrouped(&tree,al31);const aru31=unwrapGrouped(&tree,ar31);var b_al31:[2]Ast.Node.Index=undefined;if (isNonNegLitNode(&tree,aru31)) {if (z283(&tree,&b_al31,alu31)) |bc_al31| {
if (std.mem.eql(u8,bc_al31.name,"@as") and bc_al31.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_al31.params[0])),"u32")) {
const lit_x_n=unwrapGrouped(&tree,bc_al31.params[1]);if (isNonNegLitNode(&tree,lit_x_n)) {const la31=parseNonNegIntOrCharLit(trimSrc(&tree,lit_x_n)) orelse 0xFFFF_FFFF;const lb31=parseNonNegIntOrCharLit(trimSrc(&tree,aru31)) orelse 0xFFFF_FFFF;if ((la31 & lb31)<=max_x31) {const xs31=try safeExprStr(a,&tree,xlu31);const sp_x31=nodeSpan(&tree,node);
const repl_x31=try std.fmt.allocPrint(a,"({s} ^ ({s} & {s}))",.{ xs31,trimSrc(&tree,lit_x_n),trimSrc(&tree,aru31) });
try edits.append(a,.{ .start=sp_x31.start,.end=sp_x31.end,.replacement=repl_x31,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}if (tree.nodeTag(arg_v31)==.add_wrap) {const al31,const ar31=tree.nodeData(arg_v31).node_and_node;const alu31=unwrapGrouped(&tree,al31);const aru31=unwrapGrouped(&tree,ar31);if (isNonNegLitNode(&tree,aru31)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,aru31))) |add_v31| {if (tree.nodeTag(alu31)==.shr) {const sl31,const sr31=tree.nodeData(alu31).node_and_node;const slu31=unwrapGrouped(&tree,sl31);const sru31=unwrapGrouped(&tree,sr31);var b_sl31:[2]Ast.Node.Index=undefined;if (isNonNegLitNode(&tree,sru31)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sru31))) |sh_v31| {if (z283(&tree,&b_sl31,slu31)) |bc_sl31| {
if (std.mem.eql(u8,bc_sl31.name,"@as") and bc_sl31.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sl31.params[0])),"u32")) {
const x_sh31=unwrapGrouped(&tree,bc_sl31.params[1]);if (z173(&sem,x_sh31)) {if (exactStaticType(&sem,x_sh31,0)) |xty_sh31| {if (z160(xty_sh31)) {
const w_sh31:u128=if (std.mem.eql(u8,xty_sh31,"u8")) 8 else 16;
const mx_sh31=maxValueOfNarrowInt(xty_sh31).?;if (sh_v31>=1 and sh_v31 < w_sh31 and ((mx_sh31 >> @intCast(sh_v31)) + add_v31)<=mx_sh31) {const xs_sh31=try safeExprStr(a,&tree,x_sh31);const sp_sh31=nodeSpan(&tree,node);
const repl_sh31=try std.fmt.allocPrint(a,"(({s} >> {s}) +% {s})",.{ xs_sh31,trimSrc(&tree,sru31),trimSrc(&tree,aru31) });
try edits.append(a,.{ .start=sp_sh31.start,.end=sp_sh31.end,.replacement=repl_sh31,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}var b_id31:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_id31,alu31)) |bc_id31| {
if (std.mem.eql(u8,bc_id31.name,"@as") and bc_id31.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_id31.params[0])),"u32")) {
const x_id31=unwrapGrouped(&tree,bc_id31.params[1]);if (tree.nodeTag(x_id31)==.identifier) {if (exactStaticType(&sem,x_id31,0)) |xty_id31| {if (z160(xty_id31)) {const mx_id31=maxValueOfNarrowInt(xty_id31).?;if (add_v31>=1 and add_v31 < mx_id31 and z129(&sem,node,x_id31,mx_id31 - add_v31)) {const sp_id31=nodeSpan(&tree,node);
const repl_id31=try std.fmt.allocPrint(a,"({s} +% {s})",.{ tree.getNodeSource(x_id31),trimSrc(&tree,aru31) });
try edits.append(a,.{ .start=sp_id31.start,.end=sp_id31.end,.replacement=repl_id31,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}if (z59(&sem,ni)) |sink_w80| {const arg_w80=unwrapGrouped(&tree,bc.params[0]);var b_w1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_w1,arg_w80)) |bc_w1| {
if (std.mem.eql(u8,bc_w1.name,"@as") and bc_w1.params.len==2) {
const mid_w80=sem.canonType(trimSrc(&tree,bc_w1.params[0]));
if (std.mem.eql(u8,mid_w80,"u80") or std.mem.eql(u8,mid_w80,"i80") or
std.mem.eql(u8,mid_w80,"u128") or std.mem.eql(u8,mid_w80,"i128")){
const in_w80=unwrapGrouped(&tree,bc_w1.params[1]);var b_w2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_w2,in_w80)) |bc_w2| {
if (std.mem.eql(u8,bc_w2.name,"@bitCast") and bc_w2.params.len==1) {
const x_w80=unwrapGrouped(&tree,bc_w2.params[0]);if (!z42(&tree,x_w80)) {if (exactStaticType(&sem,x_w80,0)) |xty_w80| {const sp_w80=nodeSpan(&tree,node);const repl_w80=if (std.mem.eql(u8,xty_w80,sink_w80))
try safeExprStr(a,&tree,x_w80)
else
try std.fmt.allocPrint(a,"@bitCast({s})",.{trimSrc(&tree,x_w80)});
try edits.append(a,.{ .start=sp_w80.start,.end=sp_w80.end,.replacement=repl_w80,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const orig_ty_h=sem.canonType(trimSrc(&tree,bc.params[0]));const in_bc_h=unwrapGrouped(&tree,bc.params[1]);var b_h1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_h1,in_bc_h)) |bc_h1| {
if (std.mem.eql(u8,bc_h1.name,"@bitCast") and bc_h1.params.len==1) {
const arg_h=unwrapGrouped(&tree,bc_h1.params[0]);if (z246(orig_ty_h)) |alt_ty_h| {if (z278(tree.nodeTag(arg_h))) |op_s_h| {const hl,const hr=tree.nodeData(arg_h).node_and_node;const hlu=unwrapGrouped(&tree,hl);const hru=unwrapGrouped(&tree,hr);var b_hl:[2]Ast.Node.Index=undefined;var b_hr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_hl,hlu)) |bc_hl| {
if (std.mem.eql(u8,bc_hl.name,"@as") and bc_hl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_hl.params[0])),alt_ty_h) and
!isNonNegLitNode(&tree,hru) and !isAsBuiltinCallNode(&tree,hru) and !isDestInferredCastBuiltin(&tree,hru) and !z42(&tree,hru)){const in_hl=unwrapGrouped(&tree,bc_hl.params[1]);var b_hl2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_hl2,in_hl)) |bc_hl2| {
if (std.mem.eql(u8,bc_hl2.name,"@bitCast") and bc_hl2.params.len==1) {
const x_hl=unwrapGrouped(&tree,bc_hl2.params[0]);if (!z42(&tree,x_hl)) {
const xty_hl=exactStaticType(&sem,x_hl,0) orelse "";
const yty_hr=exactStaticType(&sem,hru,0) orelse "";
if (std.mem.eql(u8,xty_hl,orig_ty_h) and std.mem.eql(u8,yty_hr,alt_ty_h)) {const sp_h=nodeSpan(&tree,node);const xs_h=try safeExprStr(a,&tree,x_hl);
const repl_h=try std.fmt.allocPrint(a,"({s} {s} @as({s}, @bitCast({s})))",.{ xs_h,op_s_h,orig_ty_h,trimSrc(&tree,hru) });
try edits.append(a,.{ .start=sp_h.start,.end=sp_h.end,.replacement=repl_h,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}if (z283(&tree,&b_hr,hru)) |bc_hr| {
if (std.mem.eql(u8,bc_hr.name,"@as") and bc_hr.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_hr.params[0])),alt_ty_h) and
!isNonNegLitNode(&tree,hlu) and !isAsBuiltinCallNode(&tree,hlu) and !isDestInferredCastBuiltin(&tree,hlu) and !z42(&tree,hlu)){const in_hr=unwrapGrouped(&tree,bc_hr.params[1]);var b_hr2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_hr2,in_hr)) |bc_hr2| {
if (std.mem.eql(u8,bc_hr2.name,"@bitCast") and bc_hr2.params.len==1) {
const x_hr=unwrapGrouped(&tree,bc_hr2.params[0]);if (!z42(&tree,x_hr)) {
const xty_hr=exactStaticType(&sem,x_hr,0) orelse "";
const yty_hl=exactStaticType(&sem,hlu,0) orelse "";
if (std.mem.eql(u8,xty_hr,orig_ty_h) and std.mem.eql(u8,yty_hl,alt_ty_h)) {const sp_h=nodeSpan(&tree,node);const xs_h=try safeExprStr(a,&tree,x_hr);
const repl_h=try std.fmt.allocPrint(a,"(@as({s}, @bitCast({s})) {s} {s})",.{ orig_ty_h,trimSrc(&tree,hlu),op_s_h,xs_h });
try edits.append(a,.{ .start=sp_h.start,.end=sp_h.end,.replacement=repl_h,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}
if (std.mem.eql(u8,orig_ty_h,"u8") or std.mem.eql(u8,orig_ty_h,"u16")) {
const signed_nar_mm:[]const u8=if (std.mem.eql(u8,orig_ty_h,"u8")) "i8" else "i16";
var b_mm1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mm1,arg_h)) |bc_mm1| {
if (std.mem.eql(u8,bc_mm1.name,"@as") and bc_mm1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_mm1.params[0])),signed_nar_mm)) {
const tr_mm=unwrapGrouped(&tree,bc_mm1.params[1]);var b_mm2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mm2,tr_mm)) |bc_mm2| {
if (std.mem.eql(u8,bc_mm2.name,"@truncate") and bc_mm2.params.len==1) {
const sub_mm=unwrapGrouped(&tree,bc_mm2.params[0]);if (tree.nodeTag(sub_mm)==.sub) {const sl_mm,const sr_mm=tree.nodeData(sub_mm).node_and_node;if (z113(&sem,sl_mm)) |nl_hi| {if (z113(&sem,sr_mm)) |nl_lo| {
if (std.mem.eql(u8,nl_hi.wide_ty,"i32") and std.mem.eql(u8,nl_lo.wide_ty,"i32") and
std.mem.eql(u8,nl_hi.narrow_ty,orig_ty_h) and std.mem.eql(u8,nl_lo.narrow_ty,orig_ty_h) and
z157(&sem,node,nl_hi.inner_node,nl_lo.inner_node,orig_ty_h)){const sp_mm=nodeSpan(&tree,node);
const repl_mm=try std.fmt.allocPrint(a,"({s} - {s})",.{ tree.getNodeSource(nl_hi.inner_node),tree.getNodeSource(nl_lo.inner_node) });
try edits.append(a,.{ .start=sp_mm.start,.end=sp_mm.end,.replacement=repl_mm,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@truncate") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
if (z243(&sem,ni)) |sink_sh_u| {
const sink_bits_sh:u128=if (std.mem.eql(u8,sink_sh_u,"u8")) 8 else 16;
const max_sink_sh:u128=(@as(u128,1) << @intCast(sink_bits_sh)) - 1;const p1_sh=unwrapGrouped(&tree,bc.params[0]);if (tree.nodeTag(p1_sh)==.shl) {const sh_l,const sh_r=tree.nodeData(p1_sh).node_and_node;const sh_lu=unwrapGrouped(&tree,sh_l);const sh_ru=unwrapGrouped(&tree,sh_r);var b_sh_as:[2]Ast.Node.Index=undefined;var b_sh_ic:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sh_as,sh_lu)) |bc_sh_as| {if (z283(&tree,&b_sh_ic,sh_ru)) |bc_sh_ic| {const w_ty_sh=sem.canonType(trimSrc(&tree,bc_sh_as.params[0]));
if (std.mem.eql(u8,bc_sh_as.name,"@as") and bc_sh_as.params.len==2 and
(std.mem.eql(u8,w_ty_sh,"u16") or std.mem.eql(u8,w_ty_sh,"u32") or std.mem.eql(u8,w_ty_sh,"u64")) and
!std.mem.eql(u8,w_ty_sh,sink_sh_u) and
std.mem.eql(u8,bc_sh_ic.name,"@intCast") and bc_sh_ic.params.len==1){
const lit_sh_n=unwrapGrouped(&tree,bc_sh_as.params[1]);if (isNonNegLitNode(&tree,lit_sh_n)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_sh_n))) |lit_sh_v| {if (lit_sh_v>=1 and lit_sh_v<=max_sink_sh) {if (z238(&sem,node,bc_sh_ic.params[0])) |max_s_sh| {if (max_s_sh < sink_bits_sh and (lit_sh_v << @intCast(max_s_sh))<=max_sink_sh) {const sp_tsh=nodeSpan(&tree,node);
const repl_tsh=try std.fmt.allocPrint(a,"(@as({s}, {s}) << @intCast({s}))",.{ sink_sh_u,trimSrc(&tree,lit_sh_n),trimSrc(&tree,bc_sh_ic.params[0]) });
try edits.append(a,.{ .start=sp_tsh.start,.end=sp_tsh.end,.replacement=repl_tsh,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}
} else if (std.mem.eql(u8,sink_sh_u,"u8") and tree.nodeTag(p1_sh)==.bit_and) {
const al_m,const ar_m=tree.nodeData(p1_sh).node_and_node;const alu_m=unwrapGrouped(&tree,al_m);const aru_m=unwrapGrouped(&tree,ar_m);if (tree.nodeTag(alu_m)==.shl and isNonNegLitNode(&tree,aru_m) and (parseNonNegIntOrCharLit(trimSrc(&tree,aru_m)) orelse 0)==0xff) {const sl_m,const sr_m=tree.nodeData(alu_m).node_and_node;const slu_m=unwrapGrouped(&tree,sl_m);const sru_m=unwrapGrouped(&tree,sr_m);var b_mas:[2]Ast.Node.Index=undefined;var b_mic:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mas,slu_m)) |bc_mas| {if (z283(&tree,&b_mic,sru_m)) |bc_mic| {const w_m=sem.canonType(trimSrc(&tree,bc_mas.params[0]));
if (std.mem.eql(u8,bc_mas.name,"@as") and bc_mas.params.len==2 and
(std.mem.eql(u8,w_m,"u16") or std.mem.eql(u8,w_m,"u32") or std.mem.eql(u8,w_m,"u64")) and
isNonNegLitNode(&tree,unwrapGrouped(&tree,bc_mas.params[1])) and
(parseNonNegIntOrCharLit(trimSrc(&tree,unwrapGrouped(&tree,bc_mas.params[1]))) orelse 0)==0xff and
std.mem.eql(u8,bc_mic.name,"@intCast") and bc_mic.params.len==1){
const sub8=unwrapGrouped(&tree,bc_mic.params[0]);if (tree.nodeTag(sub8)==.sub_wrap) {const bl8,const br8=tree.nodeData(sub8).node_and_node;const blu8=unwrapGrouped(&tree,bl8);const bru8=unwrapGrouped(&tree,br8);if (isNonNegLitNode(&tree,blu8) and (parseNonNegIntOrCharLit(trimSrc(&tree,blu8)) orelse 0)==8 and
z212(&sem,node,bru8)){const sp_m8=nodeSpan(&tree,node);
const repl_m8=try std.fmt.allocPrint(a,"(@as(u8, {s}) << @intCast(8 -% {s}))",.{ trimSrc(&tree,unwrapGrouped(&tree,bc_mas.params[1])),tree.getNodeSource(bru8) });
try edits.append(a,.{ .start=sp_m8.start,.end=sp_m8.end,.replacement=repl_m8,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@divTrunc") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const dt_num=unwrapGrouped(&tree,bc.params[0]);const dt_den=unwrapGrouped(&tree,bc.params[1]);if (exactStaticType(&sem,dt_num,0)) |num_ty| {
if (std.mem.eql(u8,num_ty,"i64")) {
var b_dt1:[2]Ast.Node.Index=undefined;var b_dt2:[2]Ast.Node.Index=undefined;var b_dt3:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_dt1,dt_den)) |bc_dt1| {
if (std.mem.eql(u8,bc_dt1.name,"@as") and bc_dt1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_dt1.params[0])),"i64")) {
if (z283(&tree,&b_dt2,unwrapGrouped(&tree,bc_dt1.params[1]))) |bc_dt2| {
if (std.mem.eql(u8,bc_dt2.name,"@bitCast") and bc_dt2.params.len==1) {
if (z283(&tree,&b_dt3,unwrapGrouped(&tree,bc_dt2.params[0]))) |bc_dt3| {
if (std.mem.eql(u8,bc_dt3.name,"@as") and bc_dt3.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_dt3.params[0])),"u64")) {
const n_id=unwrapGrouped(&tree,bc_dt3.params[1]);if (z130(&sem,node,n_id)) {const sp_den=nodeSpan(&tree,dt_den);
const repl_den=try std.fmt.allocPrint(a,"@as(u32, @truncate({s}))",.{tree.getNodeSource(n_id)});
try edits.append(a,.{ .start=sp_den.start,.end=sp_den.end,.replacement=repl_den,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@intCast") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const ic_p1=unwrapGrouped(&tree,bc.params[0]);var b_ic_as:[2]Ast.Node.Index=undefined;var b_ic_tr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ic_as,ic_p1)) |bc_ic_as| {
if (std.mem.eql(u8,bc_ic_as.name,"@as") and bc_ic_as.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_ic_as.params[0])),"u32")) {
if (z283(&tree,&b_ic_tr,unwrapGrouped(&tree,bc_ic_as.params[1]))) |bc_ic_tr| {
if (std.mem.eql(u8,bc_ic_tr.name,"@truncate") and bc_ic_tr.params.len==1) {
const id_c=unwrapGrouped(&tree,bc_ic_tr.params[0]);if (z155(&sem,node,id_c)) {const sp_ic=nodeSpan(&tree,ic_p1);try edits.append(a,.{ .start=sp_ic.start,.end=sp_ic.end,.replacement=tree.getNodeSource(id_c),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}if (tree.nodeTag(ic_p1)==.shr) {if (z60(&sem,ni)) |sink_shr| {
if (sink_shr.kind!=.outer_as_branch and (std.mem.eql(u8,sink_shr.ty,"u8") or std.mem.eql(u8,sink_shr.ty,"u16") or std.mem.eql(u8,sink_shr.ty,"u32") or std.mem.eql(u8,sink_shr.ty,"u64"))) {
const shl_n,const shr_n=tree.nodeData(ic_p1).node_and_node;const shlu=unwrapGrouped(&tree,shl_n);const shru=unwrapGrouped(&tree,shr_n);if (isNonNegLitNode(&tree,shru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,shru))) |k_shr| {var b_sh1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sh1,shlu)) |bc_sh1| {
if (std.mem.eql(u8,bc_sh1.name,"@as") and bc_sh1.params.len==2) {
const u_w_ty=sem.canonType(trimSrc(&tree,bc_sh1.params[0]));
const exp_i_ty:?struct { ity:[]const u8,w:u64 }=if (std.mem.eql(u8,u_w_ty,"u64"))
.{ .ity="i64",.w=64 }
else if (std.mem.eql(u8,u_w_ty,"u32"))
.{ .ity="i32",.w=32 }
else
null;if (exp_i_ty) |ei| {if (k_shr < ei.w) {const in_ic2=unwrapGrouped(&tree,bc_sh1.params[1]);var b_sh2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sh2,in_ic2)) |bc_sh2| {
if (std.mem.eql(u8,bc_sh2.name,"@intCast") and bc_sh2.params.len==1) {
const s_expr=unwrapGrouped(&tree,bc_sh2.params[0]);if (!z42(&tree,s_expr)) {if (exactStaticType(&sem,s_expr,0)) |sty_shr| {if (std.mem.eql(u8,sty_shr,ei.ity)) {const sp_shr=nodeSpan(&tree,node);const ss_shr=try safeExprStr(a,&tree,s_expr);
const repl_shr=try std.fmt.allocPrint(a,"@intCast({s} >> {s})",.{ ss_shr,trimSrc(&tree,shru) });
try edits.append(a,.{ .start=sp_shr.start,.end=sp_shr.end,.replacement=repl_shr,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}}}}}}}}}} else if (tree.nodeTag(ic_p1)==.mod) {const outer_mod_ic=z247(&tree,sem.parents,ni);const p_mod_ic=sem.parents[outer_mod_ic];if (p_mod_ic!=0) {const pt_mod=tree.nodeTag(@enumFromInt(p_mod_ic));if (pt_mod==.shl or pt_mod==.shr) {_,const sr_mod=tree.nodeData(@enumFromInt(p_mod_ic)).node_and_node;if (@intFromEnum(sr_mod)==outer_mod_ic or @intFromEnum(unwrapGrouped(&tree,sr_mod))==ni) {const ml_n,const mr_n=tree.nodeData(ic_p1).node_and_node;const mlu=unwrapGrouped(&tree,ml_n);const mru=unwrapGrouped(&tree,mr_n);if (isNonNegLitNode(&tree,mru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru))) |pow2_v| {if (pow2_v==2 or pow2_v==4 or pow2_v==8 or pow2_v==16 or pow2_v==32 or pow2_v==64) {var b_mb1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mb1,mlu)) |bc_mb1| {
if (std.mem.eql(u8,bc_mb1.name,"@as") and bc_mb1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_mb1.params[0])),"u32")) {
const in_mbc=unwrapGrouped(&tree,bc_mb1.params[1]);var b_mb2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mb2,in_mbc)) |bc_mb2| {
if (std.mem.eql(u8,bc_mb2.name,"@bitCast") and bc_mb2.params.len==1) {
const v_id=unwrapGrouped(&tree,bc_mb2.params[0]);if (z143(&sem,node,v_id)) {const sp_mod=nodeSpan(&tree,node);
const repl_mod=try std.fmt.allocPrint(a,"@intCast({s} & {d})",.{ tree.getNodeSource(v_id),pow2_v - 1 });
try edits.append(a,.{ .start=sp_mod.start,.end=sp_mod.end,.replacement=repl_mod,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const sink_or_u=sem.canonType(trimSrc(&tree,bc.params[0]));
if (std.mem.eql(u8,sink_or_u,"u8") or std.mem.eql(u8,sink_or_u,"u16") or std.mem.eql(u8,sink_or_u,"u32")) {
const in_or_ic=unwrapGrouped(&tree,bc.params[1]);var b_oric:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_oric,in_or_ic)) |bc_oric| {
if (std.mem.eql(u8,bc_oric.name,"@intCast") and bc_oric.params.len==1) {
const band_n=unwrapGrouped(&tree,bc_oric.params[0]);if (tree.nodeTag(band_n)==.bit_and) {const bl_o,const br_o=tree.nodeData(band_n).node_and_node;const blu_o=unwrapGrouped(&tree,bl_o);const bru_o=unwrapGrouped(&tree,br_o);if (isNonNegLitNode(&tree,bru_o) and !z42(&tree,blu_o)) {const outer_or_as=z247(&tree,sem.parents,ni);const p_or=sem.parents[outer_or_as];if (p_or!=0 and tree.nodeTag(@enumFromInt(p_or))==.bit_or and !hasAnyEditInsideNode(&tree,edits.items,@enumFromInt(p_or))) {const or_l,const or_r=tree.nodeData(@enumFromInt(p_or)).node_and_node;const peer_lit_o=unwrapGrouped(&tree,if (@intFromEnum(or_l)==outer_or_as) or_r else or_l);if (isNonNegLitNode(&tree,peer_lit_o)) {if (z60(&sem,p_or)) |psink_or| {if (psink_or.kind!=.outer_as_branch and std.mem.eql(u8,psink_or.ty,sink_or_u)) {const max_or=maxValueOfNarrowInt(sink_or_u) orelse 0;const mask_ov=parseNonNegIntOrCharLit(trimSrc(&tree,bru_o)) orelse (max_or + 1);const lit_ov=parseNonNegIntOrCharLit(trimSrc(&tree,peer_lit_o)) orelse (max_or + 1);if (mask_ov<=max_or and lit_ov<=max_or) {if (exactStaticType(&sem,blu_o,0)) |ety_o| {if (z249(ety_o)) |ew_o| {const sw_o=z249(sink_or_u) orelse 64;if (ew_o > sw_o) {
const sp_por=nodeSpan(&tree,@enumFromInt(p_or));const repl_por=if (@intFromEnum(or_l)==outer_or_as)
try std.fmt.allocPrint(a,"@intCast(({s}) | {s})",.{ trimSrc(&tree,band_n),trimSrc(&tree,peer_lit_o) })
else
try std.fmt.allocPrint(a,"@intCast({s} | ({s}))",.{ trimSrc(&tree,peer_lit_o),trimSrc(&tree,band_n) });
try edits.append(a,.{ .start=sp_por.start,.end=sp_por.end,.replacement=repl_por,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@ptrCast") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const p1_sl=unwrapGrouped(&tree,bc.params[0]);var b_sl1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sl1,p1_sl)) |bc_sl1| {
if (std.mem.eql(u8,bc_sl1.name,"@alignCast") and bc_sl1.params.len==1) {
const x_sl=unwrapGrouped(&tree,bc_sl1.params[0]);if (z253(&sem,x_sl)) |sl_ty| {
const is_mut_u8_sl=std.mem.eql(u8,sl_ty,"[]u8");
const is_const_u8_sl=std.mem.eql(u8,sl_ty,"[]const u8");
if (is_mut_u8_sl or is_const_u8_sl) {if (z60(&sem,ni)) |sink_sl| {if (sink_sl.kind!=.outer_as_branch) {
const d_any_mut=std.mem.eql(u8,sink_sl.ty,"?*anyopaque") or std.mem.eql(u8,sink_sl.ty,"*anyopaque");
const d_any_const=std.mem.eql(u8,sink_sl.ty,"?*const anyopaque") or std.mem.eql(u8,sink_sl.ty,"*const anyopaque");
if ((is_mut_u8_sl and (d_any_mut or d_any_const)) or (is_const_u8_sl and d_any_const)) {const sp_sl=nodeSpan(&tree,node);
const repl_sl=try std.fmt.allocPrint(a,"{s}.ptr",.{tree.getNodeSource(x_sl)});
try edits.append(a,.{ .start=sp_sl.start,.end=sp_sl.end,.replacement=repl_sl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {
if (sink.kind!=.outer_as_branch and (std.mem.eql(u8,sink.ty,"i64") or std.mem.eql(u8,sink.ty,"u64"))) {
const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc1.params[0])),"usize")) {
const p2=unwrapGrouped(&tree,bc1.params[1]);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {
if (std.mem.eql(u8,bc2.name,"@truncate") and bc2.params.len==1) {
const x_in=unwrapGrouped(&tree,bc2.params[0]);if (exactStaticType(&sem,x_in,0)) |xty| {
if (std.mem.eql(u8,xty,"u64") or std.mem.eql(u8,xty,"i64")) {
const sp=nodeSpan(&tree,p1);const repl=try safeExprStr(a,&tree,x_in);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_tr.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="truncate",.subrule="FA9b_bitcast_usize_truncate_64bit_sink",.sink_or_target_type=try led.alloc.dupe(u8,sink.ty),.operand_type=try led.alloc.dupe(u8,xty),.sink_kind=@tagName(sink.kind) });}
n_tr += 1;continue;}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {
if (sink.kind!=.outer_as_branch and std.mem.eql(u8,sink.ty,"i32")) {
const x_node=unwrapGrouped(&tree,bc.params[0]);if (tree.nodeTag(x_node)==.bit_and) {const blhs,const brhs=tree.nodeData(x_node).node_and_node;if (z113(&sem,blhs)) |nl| {
if (std.mem.eql(u8,nl.wide_ty,"u32") and (std.mem.eql(u8,nl.narrow_ty,"u8") or std.mem.eql(u8,nl.narrow_ty,"u16"))) {
const ru_b=unwrapGrouped(&tree,brhs);if (isNonNegLitNode(&tree,ru_b)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru_b))) |lv| {if (maxValueOfNarrowInt(nl.narrow_ty)) |mv| {if (lv<=mv) {const sp=nodeSpan(&tree,node);const y_s=try safeExprStr(a,&tree,nl.inner_node);const m_s=trimSrc(&tree,ru_b);
const repl=try std.fmt.allocPrint(a,"({s} & {s})",.{ y_s,m_s });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });if (g_site_ledger) |led| {
try local_fa9_bc.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.kind="bitCast",.subrule="FA9_bitcast_narrow_mask_in_i32_sink",.sink_or_target_type="i32",.operand_type=try led.alloc.dupe(u8,nl.narrow_ty),.sink_kind=@tagName(sink.kind) });}
n_bc += 1;continue;}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@intCast") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and isAnyIntType(sink.ty)) {const x_node=unwrapGrouped(&tree,bc.params[0]);var can_peel_ic=false;if (exactStaticType(&sem,x_node,0)) |xty| {
if (std.mem.eql(u8,xty,sink.ty) or (isStrictValueSubtype(xty,sink.ty) and (!std.mem.eql(u8,sink.ty,"usize") or std.mem.eql(u8,xty,"u8") or std.mem.eql(u8,xty,"u16") or std.mem.eql(u8,xty,"u32")))) {
can_peel_ic=true;}} else if (tree.nodeTag(x_node)==.number_literal) {if (parseNonNegIntOrCharLit(trimSrc(&tree,x_node))) |lv| {
if (std.mem.eql(u8,sink.ty,"usize")) {
if (lv<=std.math.maxInt(u32)) can_peel_ic=true;} else if (maxValueOfNarrowInt(sink.ty)) |mv| {if (lv<=mv) can_peel_ic=true;}}}if (can_peel_ic) {const x_s=trimSrc(&tree,x_node);
if (!((sink.kind==.fn_return_exact or sink.kind==.fn_return_errunion) and std.mem.indexOf(u8,x_s,"-1")!=null)) {
const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,x_node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_id_ic += 1;continue;}}}}}
if (std.mem.eql(u8,bc.name,"@floatFromInt") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and isFloatType(sink.ty)) {var p1=unwrapGrouped(&tree,bc.params[0]);var is_neg_ffi=false;if (tree.nodeTag(p1)==.negation) {is_neg_ffi=true;p1=unwrapGrouped(&tree,tree.nodeData(p1).node);}var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {const int_ty=sem.canonType(trimSrc(&tree,bc1.params[0]));
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2 and isAnyIntType(int_ty) and (!is_neg_ffi or int_ty[0]=='i')) {
const lit_n=unwrapGrouped(&tree,bc1.params[1]);if (tree.nodeTag(lit_n)==.number_literal) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_n))) |lv| {if (lv<=(1 << 24) and !(is_neg_ffi and lv==1 and hasEnclosingReturn(&tree,sem.parents,ni))) {const sp=nodeSpan(&tree,node);
const sign_s:[]const u8=if (is_neg_ffi) "-" else "";
const repl=try std.fmt.allocPrint(a,"{s}{s}",.{ sign_s,trimSrc(&tree,lit_n) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_id_ic += 1;continue;}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) {
const as_ty=std.mem.trim(u8,sem.canonType(trimSrc(&tree,bc.params[0]))," \t\r\n");
const p1=unwrapGrouped(&tree,bc.params[1]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@ptrCast") and bc1.params.len==1) {
const p2=unwrapGrouped(&tree,bc1.params[0]);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {
if (std.mem.eql(u8,bc2.name,"@constCast") and bc2.params.len==1) {
if (exactStaticType(&sem,p2,0)) |cc_ty_raw| {
const cc_ty=std.mem.trim(u8,cc_ty_raw," \t\r\n");
if (std.mem.eql(u8,as_ty,cc_ty)) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,p2),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}
if (std.mem.eql(u8,bc.name,"@intCast") and bc.params.len==1) {
const ic_arg=unwrapGrouped(&tree,bc.params[0]);var b_as:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_as,ic_arg)) |bc_as| {
if (std.mem.eql(u8,bc_as.name,"@as") and bc_as.params.len==2) {
const as_ty=sem.canonType(trimSrc(&tree,bc_as.params[0]));if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and std.mem.eql(u8,sink.ty,as_ty)) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,ic_arg),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}
if (std.mem.eql(u8,bc.name,"@ptrCast") and bc.params.len==1) {
const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@alignCast") and bc1.params.len==1) {
const p2=unwrapGrouped(&tree,bc1.params[0]);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {
if (std.mem.eql(u8,bc2.name,"@as") and bc2.params.len==2) {
const mid_ptr_ty=sem.canonType(trimSrc(&tree,bc2.params[0]));if (z166(mid_ptr_ty)) {const p3=unwrapGrouped(&tree,bc2.params[1]);var b3:[2]Ast.Node.Index=undefined;if (z283(&tree,&b3,p3)) |bc3| {
if (std.mem.eql(u8,bc3.name,"@ptrCast") and bc3.params.len==1) {
const p4=unwrapGrouped(&tree,bc3.params[0]);var b4:[2]Ast.Node.Index=undefined;if (z283(&tree,&b4,p4)) |bc4| {
if (std.mem.eql(u8,bc4.name,"@alignCast") and bc4.params.len==1) {
const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,p3),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@ptrCast") and bc.params.len==1) {
const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@alignCast") and bc1.params.len==1) {
const x_ptr=unwrapGrouped(&tree,bc1.params[0]);if (z167(&sem,x_ptr)!=null) {var dest_ok=false;var dest_const_ok=false;const outer_pc=z247(&tree,sem.parents,ni);const p_pc=sem.parents[outer_pc];if (p_pc!=0) {var b_p:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_p,@enumFromInt(p_pc))) |bc_p| {
if (std.mem.eql(u8,bc_p.name,"@as") and bc_p.params.len==2 and @intFromEnum(bc_p.params[1])==outer_pc) {
const outer_as=z247(&tree,sem.parents,p_pc);const gp=sem.parents[outer_as];var inside_fa12=false;if (gp!=0) {var b_gp:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_gp,@enumFromInt(gp))) |bc_gp| {
if (std.mem.eql(u8,bc_gp.name,"@alignCast") or std.mem.eql(u8,bc_gp.name,"@ptrCast")) inside_fa12=true;}}
const d_ty_s=trimSrc(&tree,bc_p.params[0]);if (!inside_fa12 and z165(&sem,d_ty_s)) {dest_ok=true;if (z164(&sem,d_ty_s)) dest_const_ok=true;}}}}if (!dest_ok) {if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and z165(&sem,sink.ty)) {dest_ok=true;if (z164(&sem,sink.ty)) dest_const_ok=true;}}}if (dest_ok) {var final_inner=x_ptr;if (dest_const_ok) {var b_cc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_cc,x_ptr)) |bc_cc| {
if (std.mem.eql(u8,bc_cc.name,"@constCast") and bc_cc.params.len==1) {
const cc_arg=unwrapGrouped(&tree,bc_cc.params[0]);if (tree.nodeTag(cc_arg)==.string_literal or z167(&sem,cc_arg)!=null) {final_inner=cc_arg;}}}}const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,final_inner)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}
} else if (std.mem.eql(u8,bc1.name,"@constCast") and bc1.params.len==1) {
const cc_arg=unwrapGrouped(&tree,bc1.params[0]);if (tree.nodeTag(cc_arg)==.string_literal or z167(&sem,cc_arg)!=null) {var dest_const_ok=false;if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and z164(&sem,sink.ty)) {dest_const_ok=true;}}if (dest_const_ok) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,cc_arg)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}
if (std.mem.eql(u8,bc.name,"@constCast") and bc.params.len==1) {
const cc_arg=unwrapGrouped(&tree,bc.params[0]);if (tree.nodeTag(cc_arg)==.string_literal) {if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and z164(&sem,sink.ty)) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,cc_arg),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) {
const as_ty=sem.canonType(trimSrc(&tree,bc.params[0]));
const is_many_u8=std.mem.eql(u8,as_ty,"[*]u8");
const is_opt_any=std.mem.eql(u8,as_ty,"?*anyopaque");
if (is_many_u8 or is_opt_any) {const p1=unwrapGrouped(&tree,bc.params[1]);var b_pc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pc,p1)) |bc_pc| {
if (std.mem.eql(u8,bc_pc.name,"@ptrCast") and bc_pc.params.len==1) {
const p2=unwrapGrouped(&tree,bc_pc.params[0]);var b_cc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_cc,p2)) |bc_cc| {
if (std.mem.eql(u8,bc_cc.name,"@constCast") and bc_cc.params.len==1) {
const orig_p=unwrapGrouped(&tree,bc_cc.params[0]);if (z167(&sem,orig_p)!=null) {const outer_as=z247(&tree,sem.parents,ni);const p_as=sem.parents[outer_as];var ro_use_ok=false;if (p_as!=0) {const p_tag=tree.nodeTag(@enumFromInt(p_as));if (is_many_u8 and p_tag==.array_access) {const arr_n,_=tree.nodeData(@enumFromInt(p_as)).node_and_node;if (@intFromEnum(arr_n)==outer_as) {const outer_idx=z247(&tree,sem.parents,p_as);const gp=sem.parents[outer_idx];if (gp!=0) {const gp_tag=tree.nodeTag(@enumFromInt(gp));if (gp_tag==.equal_equal or gp_tag==.bang_equal or gp_tag==.less_than or gp_tag==.less_or_equal or gp_tag==.greater_than or gp_tag==.greater_or_equal) {ro_use_ok=true;}}}} else if (is_many_u8 and (p_tag==.add or p_tag==.sub)) {const plhs,_=tree.nodeData(@enumFromInt(p_as)).node_and_node;if (@intFromEnum(plhs)==outer_as) {if (z60(&sem,p_as)) |psink| {if (psink.kind!=.outer_as_branch and z164(&sem,psink.ty)) {ro_use_ok=true;}}if (!ro_use_ok) {const outer_add=z247(&tree,sem.parents,p_as);const gp=sem.parents[outer_add];if (gp!=0) {var b_gpc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_gpc,@enumFromInt(gp))) |bc_gpc| {
if (std.mem.eql(u8,bc_gpc.name,"@ptrCast") and bc_gpc.params.len==1) {
if (z60(&sem,gp)) |gpsink| {if (gpsink.kind!=.outer_as_branch and z164(&sem,gpsink.ty)) {ro_use_ok=true;}}}}}}}} else if (is_opt_any and (p_tag==.equal_equal or p_tag==.bang_equal)) {const clhs,const crhs=tree.nodeData(@enumFromInt(p_as)).node_and_node;const peer_n=if (@intFromEnum(clhs)==outer_as) crhs else clhs;const peer_s=trimSrc(&tree,unwrapGrouped(&tree,peer_n));
if (std.mem.eql(u8,peer_s,"null") or std.mem.indexOf(u8,peer_s,"null")!=null) {
ro_use_ok=true;}}}if (ro_use_ok) {
const new_ty:[]const u8=if (is_many_u8) "[*]const u8" else "?*const anyopaque";
const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@as({s}, @ptrCast({s}))",.{ new_ty,trimSrc(&tree,orig_p) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}}
if ((std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) or (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1)) {
var bc_inner_opt:?Ast.Node.Index=null;var target_u32_ok=false;
if (std.mem.eql(u8,bc.name,"@as")) {
const as_t=sem.canonType(trimSrc(&tree,bc.params[0]));
if (std.mem.eql(u8,as_t,"u32")) {
const p_in=unwrapGrouped(&tree,bc.params[1]);var b_in:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_in,p_in)) |bc_in| {
if (std.mem.eql(u8,bc_in.name,"@bitCast") and bc_in.params.len==1) {
bc_inner_opt=unwrapGrouped(&tree,bc_in.params[0]);const outer_as=z247(&tree,sem.parents,ni);const p_as=sem.parents[outer_as];if (p_as!=0) {const p_tag=tree.nodeTag(@enumFromInt(p_as));switch (p_tag) {.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,.add,.add_wrap,.sub,.sub_wrap,.bit_and,.bit_or,.bit_xor,=> {const plhs,const prhs=tree.nodeData(@enumFromInt(p_as)).node_and_node;const peer=if (@intFromEnum(plhs)==outer_as) prhs else plhs;if (exactStaticType(&sem,peer,0)) |pty| {
if (std.mem.eql(u8,pty,"u32")) target_u32_ok=true;}
},else=>{},}}if (!target_u32_ok) {if (z60(&sem,ni)) |sink| {
if (sink.kind!=.outer_as_branch and std.mem.eql(u8,sink.ty,"u32")) target_u32_ok=true;}}}}}
} else {bc_inner_opt=unwrapGrouped(&tree,bc.params[0]);const outer_bc=z247(&tree,sem.parents,ni);const p_bc=sem.parents[outer_bc];var parent_is_as=false;if (p_bc!=0) {var b_p:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_p,@enumFromInt(p_bc))) |bc_p| {
if (std.mem.eql(u8,bc_p.name,"@as")) parent_is_as=true;}}
if (!parent_is_as) {if (z60(&sem,ni)) |sink| {
if (sink.kind!=.outer_as_branch and (std.mem.eql(u8,sink.ty,"u32") or std.mem.eql(u8,sink.ty,"i32"))) target_u32_ok=true;}}}
if (target_u32_ok and bc_inner_opt!=null) {const sub_e=bc_inner_opt.?;const stag=tree.nodeTag(sub_e);if (stag==.add or stag==.sub or stag==.bit_and) {const slhs,const srhs=tree.nodeData(sub_e).node_and_node;const sru=unwrapGrouped(&tree,srhs);if (isAsNonNegLit(&sem,slhs)) |sll| {
if ((std.mem.eql(u8,sll.ty,"i32") or std.mem.eql(u8,sll.ty,"u32")) and isNonNegLitNode(&tree,sru)) {
if (parseNonNegIntOrCharLit(trimSrc(&tree,sll.lit_node))) |lv1| {if (parseNonNegIntOrCharLit(trimSrc(&tree,sru))) |lv2| {const cv_opt:?u128=switch (stag) {.add=>lv1 + lv2,.sub=>if (lv1>=lv2) lv1 - lv2 else null,.bit_and=>lv1 & lv2,else=>null,};if (cv_opt) |cv| {if (cv<=std.math.maxInt(i32)) {const op_c:[]const u8=switch (stag) {
.add => "+", .sub => "-", .bit_and => "&", else => unreachable,};
const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"({s} {s} {s})",.{ trimSrc(&tree,sll.lit_node),op_c,trimSrc(&tree,sru) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@intCast") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and isAnyIntType(sink.ty)) {var lit_cand=unwrapGrouped(&tree,bc.params[0]);var b_ic_as:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ic_as,lit_cand)) |bc_ia| {
if (std.mem.eql(u8,bc_ia.name,"@as") and bc_ia.params.len==2 and isAnyIntType(sem.canonType(trimSrc(&tree,bc_ia.params[0])))) {
lit_cand=unwrapGrouped(&tree,bc_ia.params[1]);}}if (isNonNegLitNode(&tree,lit_cand) and fitsNonNegComptimeIntInType(&tree,lit_cand,sink.ty)) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,lit_cand),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) {
const as_ty=sem.canonType(trimSrc(&tree,bc.params[0]));
if (std.mem.eql(u8,as_ty,"usize")) {
const inner=unwrapGrouped(&tree,bc.params[1]);var b_ic:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ic,inner)) |bc_ic| {
if (std.mem.eql(u8,bc_ic.name,"@intCast") and bc_ic.params.len==1) {
const lit_cand=unwrapGrouped(&tree,bc_ic.params[0]);
if (isNonNegLitNode(&tree,lit_cand) and fitsNonNegComptimeIntInType(&tree,lit_cand,"usize")) {
const outer_n=z247(&tree,sem.parents,ni);const p_id=sem.parents[outer_n];if (p_id!=0) {const p_tag=tree.nodeTag(@enumFromInt(p_id));if (p_tag==.add or p_tag==.sub or p_tag==.assign_add or p_tag==.assign_sub) {const plhs,const prhs=tree.nodeData(@enumFromInt(p_id)).node_and_node;if (@intFromEnum(prhs)==outer_n) {if (exactStaticType(&sem,plhs,0)) |plty| {if (isManyItemPtrType(plty)) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,lit_cand),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@intCast") and bc.params.len==1) {
const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2) {
const t_int=sem.canonType(trimSrc(&tree,bc1.params[0]));if (isAnyIntType(t_int)) {const x_inner=unwrapGrouped(&tree,bc1.params[1]);var peel_inner_as=false;
var replacement_x:[]const u8="";
if (!isDestInferredCastBuiltin(&tree,x_inner)) {if (exactStaticType(&sem,x_inner,0)) |xty| {if (isAnyIntType(xty) and (std.mem.eql(u8,xty,t_int) or isStrictValueSubtype(xty,t_int))) {peel_inner_as=true;replacement_x=trimSrc(&tree,x_inner);}}} else {var b_bc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bc,x_inner)) |bc_bc| {
if (std.mem.eql(u8,bc_bc.name,"@bitCast") and bc_bc.params.len==1) {
const exp_i_w:?[]const u8=if (std.mem.eql(u8,t_int,"u32")) "i32"
else if (std.mem.eql(u8,t_int,"u64")) "i64"
else if (std.mem.eql(u8,t_int,"usize")) "isize"
else if (std.mem.eql(u8,t_int,"u16")) "i16"
else null;if (exp_i_w) |iw| {const p_in=unwrapGrouped(&tree,bc_bc.params[0]);var b_in:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_in,p_in)) |bc_in| {
if (std.mem.eql(u8,bc_in.name,"@as") and bc_in.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_in.params[0])),iw)) {
const orig_y=unwrapGrouped(&tree,bc_in.params[1]);if (!isDestInferredCastBuiltin(&tree,orig_y)) {if (exactStaticType(&sem,orig_y,0)) |yty| {if (isUnsignedIntAtLeast2(yty) and isStrictValueSubtype(yty,iw)) {peel_inner_as=true;replacement_x=trimSrc(&tree,orig_y);}}}}}}}}}if (peel_inner_as) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@intCast({s})",.{replacement_x});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}} else if (tree.nodeTag(p1)==.bit_and or tree.nodeTag(p1)==.bit_or or tree.nodeTag(p1)==.bit_xor or tree.nodeTag(p1)==.shr) {const blhs,const brhs=tree.nodeData(p1).node_and_node;const ru=unwrapGrouped(&tree,brhs);if (z113(&sem,blhs)) |nl| {if (isUnsignedIntAtLeast2(nl.narrow_ty) and isNonNegLitNode(&tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru))) |lv| {const ok_narrow=if (tree.nodeTag(p1)==.shr)
(if (z242(nl.narrow_ty)) |mw| lv < mw else false)
else
(if (maxValueOfNarrowInt(nl.narrow_ty)) |mv| lv<=mv else false);if (ok_narrow) {const sp_as=nodeSpan(&tree,nl.as_node);const repl_x=try safeExprStr(a,&tree,nl.inner_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=repl_x,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_id_ic += 1;continue;}}}}}}
if (std.mem.eql(u8,bc.name,"@floatCast") and bc.params.len==1) {
if (z60(&sem,ni)) |sink| {
if (sink.kind!=.outer_as_branch and std.mem.eql(u8,sink.ty,"f32")) {
var p1=unwrapGrouped(&tree,bc.params[0]);var is_neg_fc=false;if (tree.nodeTag(p1)==.negation) {is_neg_fc=true;p1=unwrapGrouped(&tree,tree.nodeData(p1).node);}var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc1.params[0])),"f64")) {
const lit_n=unwrapGrouped(&tree,bc1.params[1]);const lit_s=trimSrc(&tree,lit_n);if (tree.nodeTag(lit_n)==.number_literal and isBitExactF64ToF32Literal(lit_s)) {const sp=nodeSpan(&tree,node);
const sign_s:[]const u8=if (is_neg_fc) "-" else "";
const repl=try std.fmt.allocPrint(a,"{s}{s}",.{ sign_s,lit_s });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_id_ic += 1;continue;}}}}}}
if (std.mem.eql(u8,bc.name,"@intCast") and bc.params.len==1) {
const outer_ic=z247(&tree,sem.parents,ni);const p_ic=sem.parents[outer_ic];var is_shift_rhs=false;if (p_ic!=0) {const p_tag=tree.nodeTag(@enumFromInt(p_ic));if (p_tag==.shl or p_tag==.shl_sat or p_tag==.shr or p_tag==.assign_shl or p_tag==.assign_shl_sat or p_tag==.assign_shr) {_,const srhs=tree.nodeData(@enumFromInt(p_ic)).node_and_node;if (@intFromEnum(unwrapGrouped(&tree,srhs))==ni or @intFromEnum(srhs)==outer_ic) {is_shift_rhs=true;}}}if (is_shift_rhs) {const p1=unwrapGrouped(&tree,bc.params[0]);var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@as") and bc1.params.len==2) {
const u_ty=sem.canonType(trimSrc(&tree,bc1.params[0]));const p2=unwrapGrouped(&tree,bc1.params[1]);var b2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b2,p2)) |bc2| {
if (std.mem.eql(u8,bc2.name,"@bitCast") and bc2.params.len==1) {
const p3=unwrapGrouped(&tree,bc2.params[0]);var b3:[2]Ast.Node.Index=undefined;if (z283(&tree,&b3,p3)) |bc3| {
if (std.mem.eql(u8,bc3.name,"@as") and bc3.params.len==2) {
const i_ty=sem.canonType(trimSrc(&tree,bc3.params[0]));
const match_64=(std.mem.eql(u8,u_ty,"usize") and std.mem.eql(u8,i_ty,"isize")) or
(std.mem.eql(u8,u_ty,"u64") and std.mem.eql(u8,i_ty,"i64"));
if (match_64) {const x_n=unwrapGrouped(&tree,bc3.params[1]);if (exactStaticType(&sem,x_n,0)) |xty| {if (isAnyIntType(xty)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@intCast({s})",.{trimSrc(&tree,x_n)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}} else {if (exactStaticType(&sem,p3,0)) |xty| {
const same_w=(std.mem.eql(u8,u_ty,"u32") and (std.mem.eql(u8,xty,"i32") or std.mem.eql(u8,xty,"u32"))) or
(std.mem.eql(u8,u_ty,"u64") and (std.mem.eql(u8,xty,"i64") or std.mem.eql(u8,xty,"u64"))) or
(std.mem.eql(u8,u_ty,"usize") and (std.mem.eql(u8,xty,"isize") or std.mem.eql(u8,xty,"usize")));
if (same_w) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@intCast({s})",.{trimSrc(&tree,p3)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}}}}}
if ((std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) or (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1)) {
if (!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {var target_uty_opt:?[]const u8=null;var not_expr_opt:?Ast.Node.Index=null;
if (std.mem.eql(u8,bc.name,"@as")) {
const uty_cm=sem.canonType(trimSrc(&tree,bc.params[0]));var b_cmbc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_cmbc,unwrapGrouped(&tree,bc.params[1]))) |bc_cmbc| {
if (std.mem.eql(u8,bc_cmbc.name,"@bitCast") and bc_cmbc.params.len==1) {
const out_cm=z247(&tree,sem.parents,ni);const p_cm=sem.parents[out_cm];if (p_cm!=0) {const pt_cm=tree.nodeTag(@enumFromInt(p_cm));if (pt_cm==.bit_and or pt_cm==.bit_or or pt_cm==.bit_xor) {const bl_cm,const br_cm=tree.nodeData(@enumFromInt(p_cm)).node_and_node;const peer_cm=unwrapGrouped(&tree,if (@intFromEnum(bl_cm)==out_cm) br_cm else bl_cm);if (!isAsBuiltinCallNode(&tree,peer_cm) and !isDestInferredCastBuiltin(&tree,peer_cm)) {if (exactStaticType(&sem,peer_cm,0)) |pty_cm| {if (std.mem.eql(u8,pty_cm,uty_cm)) {target_uty_opt=uty_cm;not_expr_opt=unwrapGrouped(&tree,bc_cmbc.params[0]);}}}}}}}} else {const out_cm=z247(&tree,sem.parents,ni);const p_cm=sem.parents[out_cm];if (p_cm!=0) {const pt_cm=tree.nodeTag(@enumFromInt(p_cm));if (pt_cm==.assign_bit_and or pt_cm==.assign_bit_or or pt_cm==.assign_bit_xor) {const al_cm,const ar_cm=tree.nodeData(@enumFromInt(p_cm)).node_and_node;if (@intFromEnum(ar_cm)==out_cm) {if (exactStaticType(&sem,unwrapGrouped(&tree,al_cm),0)) |lty_cm| {target_uty_opt=lty_cm;not_expr_opt=unwrapGrouped(&tree,bc.params[0]);}}}}}if (target_uty_opt) |uty_cm| {if (z81(uty_cm)) |sinfo_cm| {const ne_cm=not_expr_opt.?;if (tree.nodeTag(ne_cm)==.bit_not) {
const csub_cm=unwrapGrouped(&tree,tree.nodeData(ne_cm).node);if (z58(&sem,csub_cm,sinfo_cm.sty,sinfo_cm.max_pos,0)) |cval_cm| {const mask_u_cm:u64=(~cval_cm) & sinfo_cm.max_u;const sp_cm=nodeSpan(&tree,node);
const repl_cm=try std.fmt.allocPrint(a,"0x{x}",.{mask_u_cm});
if (repl_cm.len < (sp_cm.end - sp_cm.start)) {try edits.append(a,.{ .start=sp_cm.start,.end=sp_cm.end,.replacement=repl_cm,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
if (std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc.params[0])),"usize")) {
const in_pa=unwrapGrouped(&tree,bc.params[1]);var b_pabc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pabc,in_pa)) |bc_pabc| {
if (std.mem.eql(u8,bc_pabc.name,"@bitCast") and bc_pabc.params.len==1) {
const out_pa=z247(&tree,sem.parents,ni);const p_pa=sem.parents[out_pa];if (p_pa!=0) {const p_pa_tag=tree.nodeTag(@enumFromInt(p_pa));if (p_pa_tag==.assign_add) {const pl_pa,const pr_pa=tree.nodeData(@enumFromInt(p_pa)).node_and_node;if (@intFromEnum(pr_pa)==out_pa) {if (exactStaticType(&sem,unwrapGrouped(&tree,pl_pa),0)) |lty_pa| {if (isManyItemPtrType(lty_pa)) {const sp_pa=nodeSpan(&tree,node);const repl_pa=trimSrc(&tree,in_pa);if (repl_pa.len < (sp_pa.end - sp_pa.start)) {try edits.append(a,.{ .start=sp_pa.start,.end=sp_pa.end,.replacement=repl_pa,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const out_uty72=sem.canonType(trimSrc(&tree,bc.params[0]));
const exp_ity72:?[]const u8=if (std.mem.eql(u8,out_uty72,"u32"))
"i32"
else if (std.mem.eql(u8,out_uty72,"u64"))
"i64"
else
null;if (exp_ity72) |ity72a| {var b_bc72a:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bc72a,unwrapGrouped(&tree,bc.params[1]))) |bc_bc72a| {
if (std.mem.eql(u8,bc_bc72a.name,"@bitCast") and bc_bc72a.params.len==1) {
const add_n72=unwrapGrouped(&tree,bc_bc72a.params[0]);if (tree.nodeTag(add_n72)==.add and !z42(&tree,add_n72)) {const al72a,const ar72a=tree.nodeData(add_n72).node_and_node;const alu72a=unwrapGrouped(&tree,al72a);const aru72a=unwrapGrouped(&tree,ar72a);var b_ias72:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ias72,alu72a)) |bc_ias72| {
if (std.mem.eql(u8,bc_ias72.name,"@as") and bc_ias72.params.len==2 and
std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_ias72.params[0])),ity72a)){const inner_a72=unwrapGrouped(&tree,bc_ias72.params[1]);if (exactStaticType(&sem,inner_a72,0)) |aty72a| {
if (std.mem.eql(u8,aty72a,"u8") or std.mem.eql(u8,aty72a,"u16")) {
if (exactStaticType(&sem,aru72a,0)) |bty72a| {
if (std.mem.eql(u8,bty72a,"u8") or std.mem.eql(u8,bty72a,"u16")) {
const sp_72a=nodeSpan(&tree,node);
const repl_72a=try std.fmt.allocPrint(a,"(@as({s}, {s}) + {s})",.{ trimSrc(&tree,bc.params[0]),trimSrc(&tree,inner_a72),trimSrc(&tree,aru72a) });
if (repl_72a.len < (sp_72a.end - sp_72a.start)) {try edits.append(a,.{ .start=sp_72a.start,.end=sp_72a.end,.replacement=repl_72a,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
if (z60(&sem,ni)) |sink_b72| {
const w_uty72:?[]const u8=if (sink_b72.kind==.outer_as_branch) null else if (std.mem.eql(u8,sink_b72.ty,"i32")) "u32" else if (std.mem.eql(u8,sink_b72.ty,"i64")) "u64" else if (std.mem.eql(u8,sink_b72.ty,"isize")) "usize" else null;
if (w_uty72) |want_u72| {const in_bc72=unwrapGrouped(&tree,bc.params[0]);var b_as72:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_as72,in_bc72)) |bc_as72| {
if (std.mem.eql(u8,bc_as72.name,"@as") and bc_as72.params.len==2 and
std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_as72.params[0])),want_u72)){const tr_cand72=unwrapGrouped(&tree,bc_as72.params[1]);var b_tr72:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr72,tr_cand72)) |bc_tr72| {
if (std.mem.eql(u8,bc_tr72.name,"@truncate") and bc_tr72.params.len==1) {
const tr_x72=unwrapGrouped(&tree,bc_tr72.params[0]);if (z221(&sem,tr_x72)) |nuty72| {const sp_bc72=nodeSpan(&tree,node);
const repl_bc72=try std.fmt.allocPrint(a,"@as({s}, @truncate({s}))",.{ nuty72,trimSrc(&tree,tr_x72) });
if (repl_bc72.len < (sp_bc72.end - sp_bc72.start)) {try edits.append(a,.{ .start=sp_bc72.start,.end=sp_bc72.end,.replacement=repl_bc72,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const uty73a=sem.canonType(trimSrc(&tree,bc.params[0]));
const mf73:?u128=if (std.mem.eql(u8,uty73a,"u16")) 0xFFFF else if (std.mem.eql(u8,uty73a,"u32") or std.mem.eql(u8,uty73a,"u64")) 0xFFFF_FFFF else null;
if (mf73) |mfit73| {var b_ic73:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ic73,unwrapGrouped(&tree,bc.params[1]))) |bc_ic73| {
if (std.mem.eql(u8,bc_ic73.name,"@intCast") and bc_ic73.params.len==1) {
const id73=unwrapGrouped(&tree,bc_ic73.params[0]);if (tree.nodeTag(id73)==.identifier) {const id_nm73=tree.getNodeSource(id73);if (sem.resolveIdent(tree.firstToken(id73),id_nm73)) |ri73| {if (!ri73.shadowed and !ri73.is_param and ri73.decl.is_const) {if (z7(&sem,ri73.decl.decl_node)) |hi73| {if (hi73>=1 and hi73<=0xFFFF) {const out_as73=z247(&tree,sem.parents,ni);const p1_73=sem.parents[out_as73];if (p1_73!=0) {const p1_n73:Ast.Node.Index=@enumFromInt(p1_73);const p1_tag73=tree.nodeTag(p1_n73);var mul_p73:u32=if (p1_tag73==.mul) p1_73 else 0;var mlw73:u32=out_as73;var al73c:?Ast.Node.Index=null;if (p1_tag73==.add) {const al73,const ar73=tree.nodeData(p1_n73).node_and_node;const aru73=unwrapGrouped(&tree,ar73);if (@intFromEnum(al73)==out_as73 and isNonNegLitNode(&tree,aru73)) {mlw73=z247(&tree,sem.parents,p1_73);mul_p73=sem.parents[mlw73];al73c=aru73;}}if (mul_p73!=0 and tree.nodeTag(@enumFromInt(mul_p73))==.mul and !hasAnyEditInsideNode(&tree,edits.items,@enumFromInt(mul_p73))) {const ml73,const mr73=tree.nodeData(@enumFromInt(mul_p73)).node_and_node;const mru73=unwrapGrouped(&tree,mr73);if (@intFromEnum(ml73)==mlw73 and isNonNegLitNode(&tree,mru73)) {
const cv73:u128=if (al73c) |an| (parseNonNegIntOrCharLit(trimSrc(&tree,an)) orelse (mfit73 + 1)) else 0;const kv73:u128=parseNonNegIntOrCharLit(trimSrc(&tree,mru73)) orelse (mfit73 + 1);if (cv73<=0xFFFF and kv73>=1 and kv73<=mfit73 and ((hi73 - 1 + cv73) * kv73)<=mfit73) {if (z60(&sem,mul_p73)) |sk73| {if (sk73.kind!=.outer_as_branch and std.mem.eql(u8,sk73.ty,uty73a)) {const sp73=nodeSpan(&tree,@enumFromInt(mul_p73));const repl73=if (al73c) |an|
try std.fmt.allocPrint(a,"@intCast(({s} + {s}) * {s})",.{ id_nm73,trimSrc(&tree,an),trimSrc(&tree,mru73) })
else
try std.fmt.allocPrint(a,"@intCast({s} * {s})",.{ id_nm73,trimSrc(&tree,mru73) });
if (repl73.len < (sp73.end - sp73.start)) {try edits.append(a,.{ .start=sp73.start,.end=sp73.end,.replacement=repl73,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_ic += 1;continue;}}}}}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@ptrCast") and bc.params.len==1 and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const ac_n73=unwrapGrouped(&tree,bc.params[0]);var b_ac73:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ac73,ac_n73)) |bc_ac73| {
if (std.mem.eql(u8,bc_ac73.name,"@alignCast") and bc_ac73.params.len==1) {
const x_ptr73=unwrapGrouped(&tree,bc_ac73.params[0]);if (z132(&sem,x_ptr73)) |sc73| {if (z60(&sem,ni)) |sk_p73| {if (sk_p73.kind!=.outer_as_branch and z165(&sem,sk_p73.ty) and
(!sc73 or z164(&sem,sk_p73.ty))){const sp_ac73=nodeSpan(&tree,ac_n73);const repl_ac73=trimSrc(&tree,x_ptr73);if (repl_ac73.len < (sp_ac73.end - sp_ac73.start)) {try edits.append(a,.{ .start=sp_ac73.start,.end=sp_ac73.end,.replacement=repl_ac73,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}
if (std.mem.eql(u8,bc.name,"@truncate") and bc.params.len==1) {
const p1=unwrapGrouped(&tree,bc.params[0]);if (!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const out_tr_sz=z247(&tree,sem.parents,ni);const p_tr_sz=sem.parents[out_tr_sz];var parent_is_as_tr=false;if (p_tr_sz!=0) {var b_ptr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ptr,@enumFromInt(p_tr_sz))) |bc_ptr| {
if (std.mem.eql(u8,bc_ptr.name,"@as")) parent_is_as_tr=true;}}
if (!parent_is_as_tr) {var b_szd:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_szd,p1)) |bc_szd| {
if (std.mem.eql(u8,bc_szd.name,"@sizeOf") and bc_szd.params.len==1) {
if (z60(&sem,ni)) |sink_szd| {if (sink_szd.kind!=.outer_as_branch and isAnyIntType(sink_szd.ty)) {if (z234(&sem,bc_szd.params[0])) |max_szd| {if (z233(sink_szd.ty)) |max_sink_szd| {if (max_szd>=1 and max_szd<=max_sink_szd) {const sp_szd=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp_szd.start,.end=sp_szd.end,.replacement=trimSrc(&tree,p1),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}}}if (z162(&sem,p1)) |neg_l| {if (parseNonNegIntOrCharLit(trimSrc(&tree,neg_l.lit_node))) |lv| {if (z60(&sem,ni)) |sink| {
const fits_signed=(std.mem.eql(u8,sink.ty,"i8") and lv<=128) or
(std.mem.eql(u8,sink.ty,"i16") and lv<=32768) or
(std.mem.eql(u8,sink.ty,"i32") and lv<=2147483648) or
((std.mem.eql(u8,sink.ty,"i64") or std.mem.eql(u8,sink.ty,"isize")) and lv<=2147483648);
if (fits_signed and !(lv==1 and hasEnclosingReturn(&tree,sem.parents,ni))) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"-{s}",.{trimSrc(&tree,neg_l.lit_node)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}
if (std.mem.eql(u8,bc.name,"@ptrCast") and bc.params.len==1) {
const p1=unwrapGrouped(&tree,bc.params[0]);var inner_ptr=p1;var has_align_cast=false;var b1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b1,p1)) |bc1| {
if (std.mem.eql(u8,bc1.name,"@alignCast") and bc1.params.len==1) {
inner_ptr=unwrapGrouped(&tree,bc1.params[0]);has_align_cast=true;}}if (has_align_cast) {var b_mid:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mid,inner_ptr)) |bc_mid| {
if (std.mem.eql(u8,bc_mid.name,"@as") and bc_mid.params.len==2) {
var sub_arr=unwrapGrouped(&tree,bc_mid.params[1]);var b_ip1:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ip1,sub_arr)) |bc_ip1| {
if (std.mem.eql(u8,bc_ip1.name,"@ptrCast") and bc_ip1.params.len==1) {
const sub_ac=unwrapGrouped(&tree,bc_ip1.params[0]);var b_ip2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ip2,sub_ac)) |bc_ip2| {
if (std.mem.eql(u8,bc_ip2.name,"@alignCast") and bc_ip2.params.len==1) {
sub_arr=unwrapGrouped(&tree,bc_ip2.params[0]);}}}}if (tree.nodeTag(sub_arr)==.address_of) {const addr_sub_m=unwrapGrouped(&tree,tree.nodeData(sub_arr).node);const mid_ty_str=trimSrc(&tree,bc_mid.params[0]);
if ((!isConstAddressOf(&sem,addr_sub_m) or std.mem.startsWith(u8,trimSrc(&tree,addr_sub_m),"static_local_")) and isArrayElemAlignedForMidPtr(&sem,addr_sub_m,mid_ty_str)) {
if (z60(&sem,ni)) |osink| {if (osink.kind!=.outer_as_branch and z165(&sem,osink.ty)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,sub_arr)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}var dest_ptr_ty_opt:?[]const u8=null;var dest_from_direct_sink:?SinkInfo=null;const outer_pc=z247(&tree,sem.parents,ni);const p_pc=sem.parents[outer_pc];if (p_pc!=0) {var b_p:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_p,@enumFromInt(p_pc))) |bc_p| {
if (std.mem.eql(u8,bc_p.name,"@as") and bc_p.params.len==2 and @intFromEnum(bc_p.params[1])==outer_pc) {
const outer_as=z247(&tree,sem.parents,p_pc);const gp=sem.parents[outer_as];var gp_is_cast=false;if (gp!=0) {var b_gp:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_gp,@enumFromInt(gp))) |bc_gp| {
if (std.mem.eql(u8,bc_gp.name,"@ptrCast") or std.mem.eql(u8,bc_gp.name,"@alignCast")) gp_is_cast=true;}}
if (!gp_is_cast) {dest_ptr_ty_opt=sem.canonType(trimSrc(&tree,bc_p.params[0]));}}}}if (dest_ptr_ty_opt==null) {if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch) {dest_ptr_ty_opt=sink.ty;dest_from_direct_sink=sink;}}}if (dest_ptr_ty_opt) |d_ty| {if (tree.nodeTag(inner_ptr)==.address_of) {const addr_sub=unwrapGrouped(&tree,tree.nodeData(inner_ptr).node);if (exactStaticType(&sem,addr_sub,0)) |arr_ty_raw| {
const arr_ty=std.mem.trim(u8,arr_ty_raw," \t\r\n");
if (std.mem.startsWith(u8,arr_ty,"[") and !std.mem.startsWith(u8,arr_ty,"[*")) {
if (std.mem.indexOfScalar(u8,arr_ty,']')) |rb| {
const elem_ty=sem.canonType(std.mem.trim(u8,arr_ty[rb + 1 ..]," \t\r\n"));
const is_multibyte_prim=std.mem.eql(u8,elem_ty,"u16") or std.mem.eql(u8,elem_ty,"i16") or
std.mem.eql(u8,elem_ty,"u32") or std.mem.eql(u8,elem_ty,"i32") or
std.mem.eql(u8,elem_ty,"u64") or std.mem.eql(u8,elem_ty,"i64") or
std.mem.eql(u8,elem_ty,"usize") or std.mem.eql(u8,elem_ty,"isize") or
std.mem.eql(u8,elem_ty,"f32") or std.mem.eql(u8,elem_ty,"f64") or
std.mem.startsWith(u8,elem_ty,"*") or std.mem.startsWith(u8,elem_ty,"?*") or
std.mem.startsWith(u8,elem_ty,"[*") or std.mem.startsWith(u8,elem_ty,"?[*");
const is_byte_prim=std.mem.eql(u8,elem_ty,"u8") or std.mem.eql(u8,elem_ty,"i8");
const is_local_ident_var_decl=(tree.nodeTag(addr_sub)==.identifier) and blk_lv:{if (z60(&sem,ni)) |sk| {if (sk.kind==.var_decl_typed) break :blk_lv true;}break :blk_lv false;};if (is_multibyte_prim or (!has_align_cast and is_byte_prim and !is_local_ident_var_decl)) {const src_is_const=isConstAddressOf(&sem,addr_sub);
var d_rest=std.mem.trim(u8,d_ty," \t\r\n");
if (std.mem.startsWith(u8,d_rest,"?")) d_rest=std.mem.trim(u8,d_rest[1..]," \t\r\n");
var match_many=false;
if (std.mem.startsWith(u8,d_rest,"[*]const ")) {
match_many=std.mem.eql(u8,sem.canonType(std.mem.trim(u8,d_rest[9..]," \t\r\n")),elem_ty);
} else if (std.mem.startsWith(u8,d_rest,"[*]") and (has_align_cast or !src_is_const)) {
match_many=std.mem.eql(u8,sem.canonType(std.mem.trim(u8,d_rest[3..]," \t\r\n")),elem_ty);
} else if (!has_align_cast and std.mem.eql(u8,d_rest,"*const anyopaque")) {
match_many=true;
} else if (!has_align_cast and !src_is_const and std.mem.eql(u8,d_rest,"*anyopaque")) {
match_many=true;}if (match_many) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,inner_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}} else if (has_align_cast and (sem.struct_types.contains(arr_ty) or sem.container_decls.contains(arr_ty))) {const src_is_const=isConstAddressOf(&sem,addr_sub);
var d_rest=std.mem.trim(u8,d_ty," \t\r\n");
if (std.mem.startsWith(u8,d_rest,"?")) d_rest=std.mem.trim(u8,d_rest[1..]," \t\r\n");
if (std.mem.eql(u8,d_rest,"*const anyopaque") or (!src_is_const and std.mem.eql(u8,d_rest,"*anyopaque"))) {
const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,inner_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}} else if (has_align_cast and z201(arr_ty) and isPtrToPtrType(d_ty)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,inner_ptr)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}if (has_align_cast) {if (z139(&sem,inner_ptr) and z138(&sem,d_ty)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,inner_ptr)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}if (exactStaticType(&sem,inner_ptr,0)) |src_pty_raw| {
const src_pty=std.mem.trim(u8,src_pty_raw," \t\r\n");
const dst_pty=std.mem.trim(u8,d_ty," \t\r\n");
const is_src_ptr=std.mem.startsWith(u8,src_pty,"*") or std.mem.startsWith(u8,src_pty,"?*") or
std.mem.startsWith(u8,src_pty,"[*") or std.mem.startsWith(u8,src_pty,"?[*");
if (is_src_ptr and std.mem.indexOf(u8,src_pty,"anyopaque")==null and std.mem.indexOf(u8,src_pty,"align(")==null) {
if (std.mem.eql(u8,src_pty,dst_pty)) {const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,inner_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}if (dest_from_direct_sink) |dsink| {
const src_is_const=std.mem.indexOf(u8,src_pty,"const ")!=null;
const dst_is_const=std.mem.indexOf(u8,dst_pty,"const ")!=null;
if (!src_is_const or dst_is_const) {
if (std.mem.indexOf(u8,dst_pty,"anyopaque")!=null) {
const is_single_nonopt=std.mem.startsWith(u8,src_pty,"*") and !std.mem.startsWith(u8,src_pty,"*const ");
const sp=nodeSpan(&tree,node);if (is_single_nonopt and tree.nodeTag(inner_ptr)!=.add and tree.nodeTag(inner_ptr)!=.sub) {try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,inner_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });} else {
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,inner_ptr)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });}n_align_const_ptr += 1;continue;
} else if ((dsink.kind==.intra_file_call_param and (std.mem.eql(u8,dst_pty,"?[*]u8") or std.mem.eql(u8,dst_pty,"[*]u8") or std.mem.eql(u8,dst_pty,"?[*]const u8") or std.mem.eql(u8,dst_pty,"[*]const u8"))) or (isPtrToPtrType(src_pty) and isPtrToPtrType(dst_pty))) {
const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,inner_ptr)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}} else {var b_cc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_cc,inner_ptr)) |bc_cc| {
if (std.mem.eql(u8,bc_cc.name,"@constCast") and bc_cc.params.len==1) {
const cc_arg=unwrapGrouped(&tree,bc_cc.params[0]);if (tree.nodeTag(cc_arg)==.address_of) {const addr_sub=unwrapGrouped(&tree,tree.nodeData(cc_arg).node);if (exactStaticType(&sem,addr_sub,0)) |sub_ty_raw| {
const sub_ty=std.mem.trim(u8,sub_ty_raw," \t\r\n");
var d_rest=std.mem.trim(u8,d_ty," \t\r\n");
if (std.mem.startsWith(u8,d_rest,"?")) d_rest=std.mem.trim(u8,d_rest[1..]," \t\r\n");
if (sem.struct_types.contains(sub_ty) and std.mem.startsWith(u8,d_rest,"*") and std.mem.eql(u8,std.mem.trim(u8,d_rest[1..]," \t\r\n"),sub_ty)) {
const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,inner_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;} else if (z201(sub_ty) and isPtrToPtrType(d_ty)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"@ptrCast({s})",.{trimSrc(&tree,inner_ptr)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}if (!has_align_cast) {var b_cc_lit:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_cc_lit,inner_ptr)) |bc_ccl| {
if (std.mem.eql(u8,bc_ccl.name,"@constCast") and bc_ccl.params.len==1) {
const ccl_arg=unwrapGrouped(&tree,bc_ccl.params[0]);if (tree.nodeTag(ccl_arg)==.string_literal) {
var d_rest=std.mem.trim(u8,d_ty," \t\r\n");
if (std.mem.startsWith(u8,d_rest,"?")) d_rest=std.mem.trim(u8,d_rest[1..]," \t\r\n");
if (std.mem.eql(u8,d_rest,"[*:0]u8") or std.mem.eql(u8,d_rest,"[*]u8")) {
const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,inner_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}if (!has_align_cast and tree.nodeTag(inner_ptr)==.string_literal) {
var d_rest=std.mem.trim(u8,d_ty," \t\r\n");
if (std.mem.startsWith(u8,d_rest,"?")) d_rest=std.mem.trim(u8,d_rest[1..]," \t\r\n");
if (std.mem.eql(u8,d_rest,"[*:0]const u8") or std.mem.eql(u8,d_rest,"[*]const u8") or
std.mem.eql(u8,d_rest,"[]const u8") or std.mem.eql(u8,d_rest,"*const anyopaque")){
const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,inner_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}if (!has_align_cast) {if (exactStaticType(&sem,inner_ptr,0)) |src_pty_raw| {
const src_pty=std.mem.trim(u8,src_pty_raw," \t\r\n");
const dst_pty=std.mem.trim(u8,d_ty," \t\r\n");
const is_ptr_ty=std.mem.startsWith(u8,dst_pty,"*") or std.mem.startsWith(u8,dst_pty,"?*") or
std.mem.startsWith(u8,dst_pty,"[*") or std.mem.startsWith(u8,dst_pty,"?[*");
const is_src_ptr=std.mem.startsWith(u8,src_pty,"*") or std.mem.startsWith(u8,src_pty,"?*") or
std.mem.startsWith(u8,src_pty,"[*") or std.mem.startsWith(u8,src_pty,"?[*");
if (is_ptr_ty and is_src_ptr and std.mem.indexOf(u8,src_pty,"anyopaque")==null and std.mem.indexOf(u8,src_pty,"align(")==null) {
var same_or_opt_ok=false;
const src_is_opt=std.mem.startsWith(u8,src_pty,"?");
const dst_is_opt=std.mem.startsWith(u8,dst_pty,"?");
const src_base=if (src_is_opt) std.mem.trim(u8,src_pty[1..]," \t\r\n") else src_pty;
const dst_base=if (dst_is_opt) std.mem.trim(u8,dst_pty[1..]," \t\r\n") else dst_pty;
if (std.mem.indexOf(u8,dst_pty,"anyopaque")==null) {
if (!src_is_opt or dst_is_opt) {if (std.mem.eql(u8,dst_base,src_base)) {same_or_opt_ok=true;
} else if (std.mem.startsWith(u8,src_base,"[*:0]const ") and std.mem.startsWith(u8,dst_base,"[*]const ")) {
same_or_opt_ok=std.mem.eql(u8,sem.canonType(std.mem.trim(u8,src_base[11..]," \t\r\n")),sem.canonType(std.mem.trim(u8,dst_base[9..]," \t\r\n")));
} else if (std.mem.startsWith(u8,src_base,"[*:0]") and !std.mem.startsWith(u8,src_base,"[*:0]const ")) {
const s_el=sem.canonType(std.mem.trim(u8,src_base[5..]," \t\r\n"));
if (std.mem.startsWith(u8,dst_base,"[*]const ")) {
same_or_opt_ok=std.mem.eql(u8,s_el,sem.canonType(std.mem.trim(u8,dst_base[9..]," \t\r\n")));
} else if (std.mem.startsWith(u8,dst_base,"[*]")) {
same_or_opt_ok=std.mem.eql(u8,s_el,sem.canonType(std.mem.trim(u8,dst_base[3..]," \t\r\n")));}
} else if (std.mem.startsWith(u8,src_base,"[*]") and !std.mem.startsWith(u8,src_base,"[*]const ") and std.mem.startsWith(u8,dst_base,"[*]const ")) {
same_or_opt_ok=std.mem.eql(u8,sem.canonType(std.mem.trim(u8,src_base[3..]," \t\r\n")),sem.canonType(std.mem.trim(u8,dst_base[9..]," \t\r\n")));}}
} else if (std.mem.count(u8,src_pty,"*")==1) {
const src_is_const=std.mem.indexOf(u8,src_pty,"const ")!=null;
const is_ptr_arith=(tree.nodeTag(inner_ptr)==.add or tree.nodeTag(inner_ptr)==.sub);
const is_nonsent_many_u8=std.mem.eql(u8,src_base,"[*]const u8") or std.mem.eql(u8,src_base,"[*]u8");
if (!src_is_opt or dst_is_opt) {
if (((!is_ptr_arith or is_nonsent_many_u8) and std.mem.eql(u8,dst_base,"*const anyopaque")) or (!src_is_const and std.mem.eql(u8,dst_base,"*anyopaque"))) {
same_or_opt_ok=true;}}}if (same_or_opt_ok) {const sp=nodeSpan(&tree,node);
const repl=if (tree.nodeTag(inner_ptr)==.add or tree.nodeTag(inner_ptr)==.sub) try std.fmt.allocPrint(a,"({s})",.{trimSrc(&tree,inner_ptr)}) else trimSrc(&tree,inner_ptr);
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) {
const as_ty=std.mem.trim(u8,sem.canonType(trimSrc(&tree,bc.params[0]))," \t\r\n");
const inner_a=unwrapGrouped(&tree,bc.params[1]);const outer_as=z247(&tree,sem.parents,ni);const p_as=sem.parents[outer_as];if (p_as!=0 and tree.nodeTag(@enumFromInt(p_as))==.array_access) {const arr_lhs,const arr_idx=tree.nodeData(@enumFromInt(p_as)).node_and_node;if (@intFromEnum(arr_lhs)==outer_as and tree.nodeTag(inner_a)==.address_of) {const addr_sub=unwrapGrouped(&tree,tree.nodeData(inner_a).node);if (exactStaticType(&sem,addr_sub,0)) |arr_ty_raw| {
const arr_ty=std.mem.trim(u8,arr_ty_raw," \t\r\n");
if (std.mem.startsWith(u8,arr_ty,"[") and !std.mem.startsWith(u8,arr_ty,"[*")) {
if (std.mem.indexOfScalar(u8,arr_ty,']')) |rb| {
const elem_ty=sem.canonType(std.mem.trim(u8,arr_ty[rb + 1 ..]," \t\r\n"));
var fa41a_idx_safe=z153(&tree,sem.parents,p_as);if (!fa41a_idx_safe) {
var len_slice=std.mem.trim(u8,arr_ty[1..rb]," \t\r\n");
if (std.mem.indexOfScalar(u8,len_slice,':')) |col| {
len_slice=std.mem.trim(u8,len_slice[0..col]," \t\r\n");}
if (parseNonNegIntOrCharLit(len_slice)) |arr_len| {const idx_u=unwrapGrouped(&tree,arr_idx);if (isNonNegLitNode(&tree,idx_u)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,idx_u))) |idx_val| {if (idx_val < arr_len) fa41a_idx_safe=true;}} else if (z254(&sem,idx_u,false)) |ci| {if (ci.val < arr_len) fa41a_idx_safe=true;}}}var d_elem:?[]const u8=null;
if (std.mem.startsWith(u8,as_ty,"[*]const ")) {
d_elem=sem.canonType(std.mem.trim(u8,as_ty[9..]," \t\r\n"));
} else if (std.mem.startsWith(u8,as_ty,"[*]")) {
d_elem=sem.canonType(std.mem.trim(u8,as_ty[3..]," \t\r\n"));}
if (fa41a_idx_safe and d_elem!=null and std.mem.eql(u8,d_elem.?,elem_ty)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"({s})",.{trimSrc(&tree,inner_a)});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}
if (p_as!=0 and (tree.nodeTag(@enumFromInt(p_as))==.@"if" or tree.nodeTag(@enumFromInt(p_as))==.if_simple)) {
var b_pc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pc,inner_a)) |bc_pc| {
if (std.mem.eql(u8,bc_pc.name,"@ptrCast") and bc_pc.params.len==1) {
const pc_arg=unwrapGrouped(&tree,bc_pc.params[0]);if (tree.nodeTag(pc_arg)==.address_of) {const addr_sub=unwrapGrouped(&tree,tree.nodeData(pc_arg).node);if (!isConstAddressOf(&sem,addr_sub)) {if (z60(&sem,p_as)) |if_sink| {
const st=std.mem.trim(u8,if_sink.ty," \t\r\n");
if (std.mem.eql(u8,st,"?*anyopaque") or std.mem.eql(u8,st,"*anyopaque")) {
const sp=nodeSpan(&tree,node);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,pc_arg),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}
if (std.mem.eql(u8,as_ty,"u64") and p_as!=0) {
var b_tr_u64:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr_u64,inner_a)) |bc_tru| {
if (std.mem.eql(u8,bc_tru.name,"@truncate") and bc_tru.params.len==1) {
const tr_arg=unwrapGrouped(&tree,bc_tru.params[0]);if (exactStaticType(&sem,tr_arg,0)) |tr_ty| {
if (std.mem.eql(u8,tr_ty,"usize")) {
var b_pbc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pbc,@enumFromInt(p_as))) |bc_pbc| {
if (std.mem.eql(u8,bc_pbc.name,"@bitCast")) {
const sp_tr=nodeSpan(&tree,bc.params[1]);try edits.append(a,.{ .start=sp_tr.start,.end=sp_tr.end,.replacement=trimSrc(&tree,tr_arg),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_tr += 1;continue;}}}}}}}if (isUnsignedIntAtLeast2(as_ty)) {var b_bc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bc,inner_a)) |bc_bc| {
if (std.mem.eql(u8,bc_bc.name,"@bitCast") and bc_bc.params.len==1) {
var c_expr=unwrapGrouped(&tree,bc_bc.params[0]);var b_in:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_in,c_expr)) |bc_in| {
if (std.mem.eql(u8,bc_in.name,"@as") and bc_in.params.len==2 and isAnyIntType(sem.canonType(trimSrc(&tree,bc_in.params[0])))) {
c_expr=unwrapGrouped(&tree,bc_in.params[1]);}}var peer_has_as_ty=false;if (p_as!=0) {const p_tag=tree.nodeTag(@enumFromInt(p_as));switch (p_tag) {.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,.add_wrap,.sub_wrap,=> {const plhs,const prhs=tree.nodeData(@enumFromInt(p_as)).node_and_node;const peer=if (@intFromEnum(plhs)==outer_as) prhs else plhs;if (exactStaticType(&sem,peer,0)) |pty| {if (std.mem.eql(u8,pty,as_ty)) peer_has_as_ty=true;}},else=>{},}}if (z54(&sem,c_expr,0)) |ce| {if (ce.has_container_const or (ce.has_shl_as_peel and peer_has_as_ty)) {if (z233(as_ty)) |mv| {if (ce.val<=mv) {const sp=nodeSpan(&tree,node);const rendered_c=try z250(a,&sem,c_expr);const clean_c=stripOuterParensIfClean(rendered_c);const repl=if (peer_has_as_ty)
try std.fmt.allocPrint(a,"({s})",.{clean_c})
else
try std.fmt.allocPrint(a,"@as({s}, {s})",.{ trimSrc(&tree,bc.params[0]),clean_c });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}
if (std.mem.eql(u8,as_ty,"u32") and !isInsideTypeOf(&tree,sem.parents,ni)) {
const c_tag=tree.nodeTag(c_expr);if (c_tag==.mul or c_tag==.shr) {const mlhs,const mrhs=tree.nodeData(c_expr).node_and_node;const mlu=unwrapGrouped(&tree,mlhs);const mru=unwrapGrouped(&tree,mrhs);var b_ml:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ml,mlu)) |bc_ml| {
if (std.mem.eql(u8,bc_ml.name,"@as") and bc_ml.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_ml.params[0])),"i32")) {
const orig_x=unwrapGrouped(&tree,bc_ml.params[1]);if (exactStaticType(&sem,orig_x,0)) |ox_ty| {
if (std.mem.eql(u8,ox_ty,"u8") or std.mem.eql(u8,ox_ty,"u16")) {
const max_ox:u128=if (std.mem.eql(u8,ox_ty,"u8")) 255 else 65535;
var ok_mul_shr=(c_tag==.shr);if (c_tag==.mul and isNonNegLitNode(&tree,mru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru))) |kv| {if (max_ox * kv<=std.math.maxInt(i32)) ok_mul_shr=true;}}if (ok_mul_shr) {const sp=nodeSpan(&tree,node);
const op_s:[]const u8=if (c_tag==.mul) "*" else ">>";
const repl=try std.fmt.allocPrint(a,"(@as({s}, {s}) {s} {s})",.{ trimSrc(&tree,bc.params[0]),trimSrc(&tree,orig_x),op_s,trimSrc(&tree,mru) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}} else if (c_tag==.bit_and or c_tag==.bit_or or c_tag==.bit_xor) {const blhs,const brhs=tree.nodeData(c_expr).node_and_node;const blu=unwrapGrouped(&tree,blhs);const bru=unwrapGrouped(&tree,brhs);var b_bl:[2]Ast.Node.Index=undefined;var b_br:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bl,blu)) |bc_bl| {if (z283(&tree,&b_br,bru)) |bc_br| {
if (std.mem.eql(u8,bc_bl.name,"@as") and bc_bl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_bl.params[0])),"i32") and
std.mem.eql(u8,bc_br.name,"@as") and bc_br.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_br.params[0])),"i32")){
const ox=unwrapGrouped(&tree,bc_bl.params[1]);const oy=unwrapGrouped(&tree,bc_br.params[1]);if (exactStaticType(&sem,ox,0)) |ox_ty| {if (exactStaticType(&sem,oy,0)) |oy_ty| {
if (std.mem.eql(u8,ox_ty,oy_ty) and (std.mem.eql(u8,ox_ty,"u8") or std.mem.eql(u8,ox_ty,"u16"))) {
const op_s:[]const u8=switch (c_tag) {
.bit_and => "&", .bit_or => "|", .bit_xor => "^", else => unreachable,};
var cmp_zero_peel=false;if (p_as!=0) {const p_tag=tree.nodeTag(@enumFromInt(p_as));if (p_tag==.equal_equal or p_tag==.bang_equal) {const plhs,const prhs=tree.nodeData(@enumFromInt(p_as)).node_and_node;const peer=unwrapGrouped(&tree,if (@intFromEnum(plhs)==outer_as) prhs else plhs);if (isNonNegLitNode(&tree,peer)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,peer))) |pv| {
if (pv<=(if (std.mem.eql(u8,ox_ty,"u8")) @as(u128,255) else @as(u128,65535))) cmp_zero_peel=true;}}}}
const sp=nodeSpan(&tree,node);const repl=if (cmp_zero_peel)
try std.fmt.allocPrint(a,"({s} {s} {s})",.{ trimSrc(&tree,ox),op_s,trimSrc(&tree,oy) })
else
try std.fmt.allocPrint(a,"@as({s}, {s} {s} {s})",.{ trimSrc(&tree,bc.params[0]),trimSrc(&tree,ox),op_s,trimSrc(&tree,oy) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}}}
if (std.mem.eql(u8,bc.name,"@intFromPtr") and bc.params.len==1) {
const p1=unwrapGrouped(&tree,bc.params[0]);var b_as:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_as,p1)) |bc_as| {
if (std.mem.eql(u8,bc_as.name,"@as") and bc_as.params.len==2) {
const in_p=unwrapGrouped(&tree,bc_as.params[1]);if (tree.nodeTag(in_p)==.address_of) {const addr_sub=unwrapGrouped(&tree,tree.nodeData(in_p).node);if (exactStaticType(&sem,addr_sub,0)) |aty| {
if (std.mem.startsWith(u8,std.mem.trim(u8,aty," \t\r\n"),"[")) {
const sp=nodeSpan(&tree,bc.params[0]);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,in_p),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}} else {var b_pc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pc,in_p)) |bc_pc| {
if (std.mem.eql(u8,bc_pc.name,"@ptrCast") and bc_pc.params.len==1) {
const orig_ptr=unwrapGrouped(&tree,bc_pc.params[0]);if (z170(exactStaticType(&sem,orig_ptr,0))) {const sp=nodeSpan(&tree,bc.params[0]);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=trimSrc(&tree,orig_ptr),.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_align_const_ptr += 1;continue;}}}}}}}
if (std.mem.eql(u8,bc.name,"@bitCast") and bc.params.len==1) {
const outer_bc=z247(&tree,sem.parents,ni);const p_bc=sem.parents[outer_bc];var parent_is_as=false;if (p_bc!=0) {var b_p:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_p,@enumFromInt(p_bc))) |bc_p| {
if (std.mem.eql(u8,bc_p.name,"@as")) parent_is_as=true;}}
if (!parent_is_as) {if (z60(&sem,ni)) |sink| {const p1=unwrapGrouped(&tree,bc.params[0]);if (sink.kind!=.outer_as_branch and isUnsignedIntAtLeast2(sink.ty)) {var b_in:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_in,p1)) |bc_in| {
if (std.mem.eql(u8,bc_in.name,"@as") and bc_in.params.len==2 and isAnyIntType(sem.canonType(trimSrc(&tree,bc_in.params[0])))) {
var c_cand=unwrapGrouped(&tree,bc_in.params[1]);var is_trunc=false;var b_tr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr,c_cand)) |bc_tr| {
if (std.mem.eql(u8,bc_tr.name,"@truncate") and bc_tr.params.len==1) {
c_cand=unwrapGrouped(&tree,bc_tr.params[0]);is_trunc=true;}}if (z54(&sem,c_cand,0)) |ce| {if (ce.has_container_const) {if (z233(sink.ty)) |mv| {if (ce.val<=mv) {const sp=nodeSpan(&tree,node);const repl=stripOuterParensIfClean(trimSrc(&tree,c_cand));try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;if (is_trunc) n_tr += 1;continue;}}}}}}}
if (std.mem.eql(u8,sink.ty,"u32")) {
if (sink.kind!=.outer_as_branch and (tree.nodeTag(p1)==.shl or tree.nodeTag(p1)==.shr)) {const s_lhs,const s_rhs=tree.nodeData(p1).node_and_node;const s_lu=unwrapGrouped(&tree,s_lhs);const s_ru=unwrapGrouped(&tree,s_rhs);if (isNonNegLitNode(&tree,s_ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,s_ru))) |k_v| {var b_sl:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sl,s_lu)) |bc_sl| {
if (std.mem.eql(u8,bc_sl.name,"@as") and bc_sl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sl.params[0])),"i32")) {
const orig_x=unwrapGrouped(&tree,bc_sl.params[1]);if (exactStaticType(&sem,orig_x,0)) |ox_ty| {const sh_ok=if (tree.nodeTag(p1)==.shr)
((std.mem.eql(u8,ox_ty,"u8") or std.mem.eql(u8,ox_ty,"u16")) and k_v < 31)
else
((std.mem.eql(u8,ox_ty,"u8") and k_v<=23) or (std.mem.eql(u8,ox_ty,"u16") and k_v<=15));
if (sh_ok) {const sp=nodeSpan(&tree,node);
const op_str:[]const u8=if (tree.nodeTag(p1)==.shr) ">>" else "<<";
const repl=try std.fmt.allocPrint(a,"(@as(u32, {s}) {s} {s})",.{ trimSrc(&tree,orig_x),op_str,trimSrc(&tree,s_ru) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}} else {var b_in:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_in,p1)) |bc_in| {
if (std.mem.eql(u8,bc_in.name,"@as") and bc_in.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_in.params[0])),"i32")) {
const orig_x=unwrapGrouped(&tree,bc_in.params[1]);if (!isDestInferredCastBuiltin(&tree,orig_x)) {if (exactStaticType(&sem,orig_x,0)) |ox_ty| {
if (std.mem.eql(u8,ox_ty,"u8") or std.mem.eql(u8,ox_ty,"u16")) {
var allow_u32_peel=(sink.kind!=.outer_as_branch);
if (!allow_u32_peel and p_bc!=0 and (tree.nodeTag(@enumFromInt(p_bc))==.@"if" or tree.nodeTag(@enumFromInt(p_bc))==.if_simple)) {
if (tree.fullIf(@enumFromInt(p_bc))) |fi| {if (fi.ast.else_expr.unwrap()) |else_n| {const tu=unwrapGrouped(&tree,fi.ast.then_expr);const eu=unwrapGrouped(&tree,else_n);const peer_n=if (@intFromEnum(tu)==ni or @intFromEnum(fi.ast.then_expr)==outer_bc) eu else tu;if (isNonNegLitNode(&tree,peer_n) and fitsNonNegComptimeIntInType(&tree,peer_n,ox_ty)) {allow_u32_peel=true;}}}}if (allow_u32_peel) {const sp=nodeSpan(&tree,node);const repl=try safeExprStr(a,&tree,orig_x);try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}const p1_tag=tree.nodeTag(p1);if (sink.kind!=.outer_as_branch and (p1_tag==.bit_and or p1_tag==.bit_or or p1_tag==.bit_xor)) {const blhs,const brhs=tree.nodeData(p1).node_and_node;const blu=unwrapGrouped(&tree,blhs);const bru=unwrapGrouped(&tree,brhs);var b_bl:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bl,blu)) |bc_bl| {
if (std.mem.eql(u8,bc_bl.name,"@as") and bc_bl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_bl.params[0])),"i32")) {
const ox=unwrapGrouped(&tree,bc_bl.params[1]);if (exactStaticType(&sem,ox,0)) |ox_ty| {
if (std.mem.eql(u8,ox_ty,"u8") or std.mem.eql(u8,ox_ty,"u16")) {
const op_s:[]const u8=switch (p1_tag) {
.bit_and => "&", .bit_or => "|", .bit_xor => "^", else => unreachable,};
var b_br:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_br,bru)) |bc_br| {
if (std.mem.eql(u8,bc_br.name,"@as") and bc_br.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_br.params[0])),"i32")) {
const oy=unwrapGrouped(&tree,bc_br.params[1]);if (exactStaticType(&sem,oy,0)) |oy_ty| {if (std.mem.eql(u8,ox_ty,oy_ty)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"({s} {s} {s})",.{ trimSrc(&tree,ox),op_s,trimSrc(&tree,oy) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}} else if (p1_tag==.bit_and and isNonNegLitNode(&tree,bru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,bru))) |mv_lit| {
const max_ox:u128=if (std.mem.eql(u8,ox_ty,"u8")) 255 else 65535;
if (mv_lit<=max_ox) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"({s} & {s})",.{ trimSrc(&tree,ox),trimSrc(&tree,bru) });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}if (p1_tag==.sub) {const slhs,const srhs=tree.nodeData(p1).node_and_node;const slu=unwrapGrouped(&tree,slhs);const sru=unwrapGrouped(&tree,srhs);var b_sl:[2]Ast.Node.Index=undefined;var b_sr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sl,slu)) |bc_sl| {if (z283(&tree,&b_sr,sru)) |bc_sr| {
if (std.mem.eql(u8,bc_sl.name,"@as") and bc_sl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sl.params[0])),"i32") and
std.mem.eql(u8,bc_sr.name,"@as") and bc_sr.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sr.params[0])),"i32")){
const oa=unwrapGrouped(&tree,bc_sl.params[1]);const ob=unwrapGrouped(&tree,bc_sr.params[1]);if (exactStaticType(&sem,oa,0)) |oa_ty| {if (exactStaticType(&sem,ob,0)) |ob_ty| {
if (std.mem.eql(u8,oa_ty,ob_ty) and (std.mem.eql(u8,oa_ty,"u8") or std.mem.eql(u8,oa_ty,"u16"))) {
const a_s=trimSrc(&tree,oa);const b_s=trimSrc(&tree,ob);var guarded_ok=false;var p_cur=outer_bc;var steps_g:usize=0;while (steps_g < 4 and sem.parents[p_cur]!=0) :(steps_g += 1) {const par_id=sem.parents[p_cur];const par_n:Ast.Node.Index=@enumFromInt(par_id);if (tree.fullIf(par_n)) |fif| {const cond_u=unwrapGrouped(&tree,fif.ast.cond_expr);const ctag=tree.nodeTag(cond_u);if (ctag==.greater_or_equal or ctag==.greater_than) {const cl,const cr=tree.nodeData(cond_u).node_and_node;const cl_s=trimSrc(&tree,unwrapGrouped(&tree,cl));const cr_s=trimSrc(&tree,unwrapGrouped(&tree,cr));if (@intFromEnum(fif.ast.then_expr)==p_cur and std.mem.eql(u8,cl_s,a_s) and std.mem.eql(u8,cr_s,b_s)) {if (!z97(&sem,fif.ast.then_expr,node,oa,ob,a_s,b_s)) {guarded_ok=true;}} else if (fif.ast.else_expr.unwrap()) |en| {if (@intFromEnum(en)==p_cur and std.mem.eql(u8,cl_s,b_s) and std.mem.eql(u8,cr_s,a_s)) {if (!z97(&sem,en,node,oa,ob,a_s,b_s)) {guarded_ok=true;}}}}break;}const ptag_g=tree.nodeTag(par_n);
if (ptag_g!=.@"return" and ptag_g!=.block and ptag_g!=.block_semicolon and ptag_g!=.block_two and ptag_g!=.block_two_semicolon) {
break;}p_cur=z247(&tree,sem.parents,par_id);}if (guarded_ok) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"({s} - {s})",.{ a_s,b_s });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;continue;}}}}}}}}}}
if (std.mem.eql(u8,sink.ty,"u8") or std.mem.eql(u8,sink.ty,"u16")) {
const want_signed=if (std.mem.eql(u8,sink.ty,"u8")) "i8" else "i16";
var b_i8:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_i8,p1)) |bc_i8| {
if (std.mem.eql(u8,bc_i8.name,"@as") and bc_i8.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_i8.params[0])),want_signed)) {
const tr_cand=unwrapGrouped(&tree,bc_i8.params[1]);var b_tr8:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr8,tr_cand)) |bc_tr8| {
if (std.mem.eql(u8,bc_tr8.name,"@truncate") and bc_tr8.params.len==1) {
const inner_tr=unwrapGrouped(&tree,bc_tr8.params[0]);
if (std.mem.eql(u8,sink.ty,"u8")) {
if (tree.fullIf(inner_tr)) |fif| {if (fif.ast.else_expr.unwrap()) |else_n| {const cond_u=unwrapGrouped(&tree,fif.ast.cond_expr);const then_u=unwrapGrouped(&tree,fif.ast.then_expr);const else_u=unwrapGrouped(&tree,else_n);if (tree.nodeTag(cond_u)==.bool_and and tree.nodeTag(then_u)==.add) {const alhs,const arhs=tree.nodeData(then_u).node_and_node;const alu=unwrapGrouped(&tree,alhs);const aru=unwrapGrouped(&tree,arhs);var b_th:[2]Ast.Node.Index=undefined;var b_el:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_th,alu)) |bc_th| {if (z283(&tree,&b_el,else_u)) |bc_el| {
if (std.mem.eql(u8,bc_th.name,"@as") and bc_th.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_th.params[0])),"i32") and
std.mem.eql(u8,bc_el.name,"@as") and bc_el.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_el.params[0])),"i32") and
std.mem.eql(u8,trimSrc(&tree,aru),"32")){
const e_th=unwrapGrouped(&tree,bc_th.params[1]);const e_el=unwrapGrouped(&tree,bc_el.params[1]);const e_s=trimSrc(&tree,e_th);if (std.mem.eql(u8,e_s,trimSrc(&tree,e_el))) {if (exactStaticType(&sem,e_th,0)) |e_ty| {
if (std.mem.eql(u8,e_ty,"u8")) {
const cl,const cr=tree.nodeData(cond_u).node_and_node;const cl_u=unwrapGrouped(&tree,cl);const cr_u=unwrapGrouped(&tree,cr);if (tree.nodeTag(cl_u)==.less_or_equal and tree.nodeTag(cr_u)==.less_or_equal) {const l1,const r1=tree.nodeData(cl_u).node_and_node;const l2,const r2=tree.nodeData(cr_u).node_and_node;
if (std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,l1)),"'A'") and
std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,r1)),e_s) and
std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,l2)),e_s) and
std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,r2)),"'Z'")){
const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"if (('A' <= {s}) and ({s} <= 'Z')) {s} + 32 else {s}",.{ e_s,e_s,e_s,e_s });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;n_tr += 1;continue;}}}}}}}}}}} else if (tree.nodeTag(inner_tr)==.add) {const alhs,const arhs=tree.nodeData(inner_tr).node_and_node;const alu=unwrapGrouped(&tree,alhs);var b_al:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_al,alu)) |bc_al| {
if (std.mem.eql(u8,bc_al.name,"@as") and bc_al.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_al.params[0])),"i32")) {
const e_node=unwrapGrouped(&tree,bc_al.params[1]);const e_s=trimSrc(&tree,e_node);if (exactStaticType(&sem,e_node,0)) |e_ty| {
if (std.mem.eql(u8,e_ty,"u8") and std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,arhs)),"'a' - 'A'")) {
const ret_outer=z247(&tree,sem.parents,ni);const ret_p=sem.parents[ret_outer];
if (ret_p!=0 and tree.nodeTag(@enumFromInt(ret_p))==.@"return") {
const if_p=sem.parents[ret_p];if (if_p!=0) {if (tree.fullIf(@enumFromInt(if_p))) |fif| {const cond_u=unwrapGrouped(&tree,fif.ast.cond_expr);if (tree.nodeTag(cond_u)==.bool_and) {const cl,const cr=tree.nodeData(cond_u).node_and_node;const cl_u=unwrapGrouped(&tree,cl);const cr_u=unwrapGrouped(&tree,cr);if (tree.nodeTag(cl_u)==.greater_or_equal and tree.nodeTag(cr_u)==.less_or_equal) {const l1,const r1=tree.nodeData(cl_u).node_and_node;const l2,const r2=tree.nodeData(cr_u).node_and_node;if (std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,l1)),e_s) and
std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,r1)),"'A'") and
std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,l2)),e_s) and
std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,r2)),"'Z'")){
const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"({s} + ('a' - 'A'))",.{e_s});
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;n_tr += 1;continue;}}}}}}}}}}}}if (tree.nodeTag(inner_tr)==.sub) {const slhs,const srhs=tree.nodeData(inner_tr).node_and_node;const slu=unwrapGrouped(&tree,slhs);const sru=unwrapGrouped(&tree,srhs);var b_sl:[2]Ast.Node.Index=undefined;var b_sr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sl,slu)) |bc_sl| {if (z283(&tree,&b_sr,sru)) |bc_sr| {
if (std.mem.eql(u8,bc_sl.name,"@as") and bc_sl.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sl.params[0])),"i32") and
std.mem.eql(u8,bc_sr.name,"@as") and bc_sr.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sr.params[0])),"i32")){
const oa=unwrapGrouped(&tree,bc_sl.params[1]);const ob=unwrapGrouped(&tree,bc_sr.params[1]);if (exactStaticType(&sem,oa,0)) |oa_ty| {if (exactStaticType(&sem,ob,0)) |ob_ty| {if (std.mem.eql(u8,oa_ty,sink.ty) and std.mem.eql(u8,ob_ty,sink.ty)) {const a_s=trimSrc(&tree,oa);const b_s=trimSrc(&tree,ob);if (p_bc!=0) {if (tree.fullIf(@enumFromInt(p_bc))) |fif| {const cond_u=unwrapGrouped(&tree,fif.ast.cond_expr);if ((tree.nodeTag(cond_u)==.greater_than or tree.nodeTag(cond_u)==.greater_or_equal) and @intFromEnum(fif.ast.then_expr)==outer_bc) {const cl,const cr=tree.nodeData(cond_u).node_and_node;if (std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,cl)),a_s) and std.mem.eql(u8,trimSrc(&tree,unwrapGrouped(&tree,cr)),b_s)) {const sp=nodeSpan(&tree,node);
const repl=try std.fmt.allocPrint(a,"({s} - {s})",.{ a_s,b_s });
try edits.append(a,.{ .start=sp.start,.end=sp.end,.replacement=repl,.rule_id=.FA4_dest_inferred_cast_and_shift_peel });n_bc += 1;n_tr += 1;continue;}}}}}}}}}}}}}}}}}}}}if (edits.items.len==0) return false;if (try renderAppliedSpanEdits(gpa,current.*,edits.items)) |cand_z| {const cand_audit=try audit.auditSource(gpa,cand_z);if ((!cur_audit.passesHardZeroGates() or cand_audit.passesHardZeroGates()) and cand_audit.paretoImproves(cur_audit.*,cand_z.len,current.*.len)) {gpa.free(current.*);current.*=cand_z;cur_audit.*=cand_audit;rstats.sites_applied[@intFromEnum(RuleId.FA4_dest_inferred_cast_and_shift_peel)] += n_ic + n_tr + n_bc + n_sh + n_id_ic + n_align_const_ptr;rstats.fa4_intcast_sink_sites += n_ic;rstats.fa4_truncate_sink_sites += n_tr;rstats.fa4_bitcast_sink_sites += n_bc;rstats.fa4_shift_lit_sites += n_sh;rstats.fa4_identity_intcast_sites += n_id_ic;rstats.fa22_align_const_ptr_sites += n_align_const_ptr;if (g_site_ledger) |led| {try led.fa7_bridge_sites.appendSlice(led.alloc,local_fa7.items);try led.fa9_truncate_sites.appendSlice(led.alloc,local_fa9_tr.items);try led.fa9_bitcast_sites.appendSlice(led.alloc,local_fa9_bc.items);}return true;}gpa.free(cand_z);}return false;}
fn z110(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?struct {as_node:Ast.Node.Index,ty:[]const u8,inner_node:Ast.Node.Index,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return null;
if (!std.mem.eql(u8,bc.name,"@as") or bc.params.len!=2) return null;
const ty=sem.canonType(trimSrc(tree,bc.params[0]));if (!isAnyIntType(ty)) return null;const inner=unwrapGrouped(tree,bc.params[1]);if (z254(sem,inner,true)) |ci| {const mv=z233(ty) orelse return null;if (ci.val<=mv) {return .{ .as_node=u,.ty=ty,.inner_node=inner };}return null;}
if (tree.nodeTag(inner)==.sub and ty.len>=2 and ty[0]=='i') {
const slhs,const srhs=tree.nodeData(inner).node_and_node;const slu=unwrapGrouped(tree,slhs);const sru=unwrapGrouped(tree,srhs);if (tree.nodeTag(slu)==.negation and isNonNegLitNode(tree,sru)) {const neg_sub=unwrapGrouped(tree,tree.nodeData(slu).node);if (z254(sem,neg_sub,true)) |ci| {
if (ci.ty_str.len>=2 and ci.ty_str[0]=='i') {
const lv2=parseNonNegIntOrCharLit(trimSrc(tree,sru)) orelse return null;if (ci.val<=std.math.maxInt(i64) and lv2<=std.math.maxInt(i64)) {const v:i128=-@as(i128,@intCast(ci.val)) - @as(i128,@intCast(lv2));const c_bnds=z108(ci.ty_str) orelse return null;const t_bnds=z108(ty) orelse return null;if (v>=c_bnds.lo and v<=c_bnds.hi and v>=t_bnds.lo and v<=t_bnds.hi) {return .{ .as_node=u,.ty=ty,.inner_node=inner };}}}}}}return null;}fn z56(sem:*const SemanticIndex,raw_node:Ast.Node.Index,depth:usize) ?u128 {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (isNonNegLitNode(tree,u)) {return parseNonNegIntOrCharLit(trimSrc(tree,u));}const tag=tree.nodeTag(u);if (tag==.add or tag==.add_wrap or tag==.sub or tag==.sub_wrap or
tag==.mul or tag==.mul_wrap or tag==.bit_and or tag==.bit_or or tag==.bit_xor or
tag==.shl or tag==.shr){const lhs,const rhs=tree.nodeData(u).node_and_node;const lv=z56(sem,lhs,depth + 1) orelse return null;const rv=z56(sem,rhs,depth + 1) orelse return null;if (lv > std.math.maxInt(u64) or rv > std.math.maxInt(u64)) return null;return switch (tag) {.add,.add_wrap=>lv + rv,.sub,.sub_wrap=>if (lv>=rv) lv - rv else null,.mul,.mul_wrap=>lv * rv,.bit_and=>lv & rv,.bit_or=>lv | rv,.bit_xor=>lv ^ rv,.shl=>if (rv < 64 and lv<=(@as(u128,std.math.maxInt(u64)) >> @intCast(rv))) lv << @intCast(rv) else null,.shr=>if (rv < 64) lv >> @intCast(rv) else null,else=>null,};}return null;}fn z111(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?struct {as_node:Ast.Node.Index,ty:[]const u8,expr_node:Ast.Node.Index,val:u128,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return null;
if (!std.mem.eql(u8,bc.name,"@as") or bc.params.len!=2) return null;
const ty=sem.canonType(trimSrc(tree,bc.params[0]));if (!isAnyIntType(ty)) return null;const expr_u=unwrapGrouped(tree,bc.params[1]);if (isNonNegLitNode(tree,expr_u)) return null;const val=z56(sem,expr_u,0) orelse return null;const mv=z233(ty) orelse return null;if (val > mv) return null;return .{ .as_node=u,.ty=ty,.expr_node=expr_u,.val=val };}fn isAsNonNegLit(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?struct {as_node:Ast.Node.Index,ty:[]const u8,lit_node:Ast.Node.Index,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return null;
if (!std.mem.eql(u8,bc.name,"@as") or bc.params.len!=2) return null;
const ty=sem.canonType(trimSrc(tree,bc.params[0]));
if (!isConcretePrimitiveType(ty) or std.mem.eql(u8,ty,"bool")) return null;
const lit_u=unwrapGrouped(tree,bc.params[1]);if (!isNonNegLitNode(tree,lit_u)) return null;return .{ .as_node=u,.ty=ty,.lit_node=lit_u };}fn z113(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?struct {as_node:Ast.Node.Index,wide_ty:[]const u8,inner_node:Ast.Node.Index,narrow_ty:[]const u8,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return null;
if (!std.mem.eql(u8,bc.name,"@as") or bc.params.len!=2) return null;
const wide_ty=sem.canonType(trimSrc(tree,bc.params[0]));const inner=unwrapGrouped(tree,bc.params[1]);if (isFloatType(wide_ty)) {var f_inner=inner;var b_fc:[2]Ast.Node.Index=undefined;if (z283(tree,&b_fc,inner)) |bc_fc| {
if (std.mem.eql(u8,bc_fc.name,"@floatCast") and bc_fc.params.len==1) {
f_inner=unwrapGrouped(tree,bc_fc.params[0]);}}if (!isDestInferredCastBuiltin(tree,f_inner)) {if (exactStaticType(sem,f_inner,0)) |f_narrow_ty| {if (z210(f_narrow_ty,wide_ty)) {return .{ .as_node=u,.wide_ty=wide_ty,.inner_node=f_inner,.narrow_ty=f_narrow_ty };}}}return null;}if (isDestInferredCastBuiltin(tree,inner)) return null;const narrow_ty=exactStaticType(sem,inner,0) orelse return null;if (!isStrictValueSubtype(narrow_ty,wide_ty)) return null;return .{ .as_node=u,.wide_ty=wide_ty,.inner_node=inner,.narrow_ty=narrow_ty };}fn hasAnyEditInsideNode(tree:*const Ast,edits:[]const SpanEdit,node:Ast.Node.Index) bool {const sp=nodeSpan(tree,node);for (edits) |e| {if (e.start < sp.end and e.end > sp.start) return true;}return false;}fn isAsBuiltinCallNode(tree:*const Ast,raw_node:Ast.Node.Index) bool {var u=unwrapGrouped(tree,raw_node);while (true) {const tag=tree.nodeTag(u);if (tag==.negation or tag==.negation_wrap or tag==.bit_not) {u=unwrapGrouped(tree,tree.nodeData(u).node);} else if (tag==.shl or tag==.shr) {const slhs_raw,const srhs_raw=tree.nodeData(u).node_and_node;const slhs=unwrapGrouped(tree,slhs_raw);const srhs=unwrapGrouped(tree,srhs_raw);
var b_s:[2]Ast.Node.Index=undefined;if (z283(tree,&b_s,slhs)) |bc_s| {
if (std.mem.eql(u8,bc_s.name,"@as") and bc_s.params.len==2 and isNonNegLitNode(tree,unwrapGrouped(tree,bc_s.params[1])) and isNonNegLitNode(tree,srhs)) {
return true;}}break;} else break;}var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,u)) |bc| {
return std.mem.eql(u8,bc.name,"@as");}
return false;}fn z42(tree:*const Ast,raw_node:Ast.Node.Index) bool {const s=trimSrc(tree,raw_node);
return std.mem.indexOf(u8,s,"@min")!=null or std.mem.indexOf(u8,s,"@max")!=null;}
fn z211(tree:*const Ast,raw_node:Ast.Node.Index) bool {const u=unwrapGrouped(tree,raw_node);return switch (tree.nodeTag(u)) {.array_access,.field_access,.deref,.unwrap_optional=>true,else=>false,};}fn z189(sem:*const SemanticIndex,raw_node:Ast.Node.Index,peer_node:Ast.Node.Index) bool {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (z42(tree,u)) return false;const tag=tree.nodeTag(u);switch (tag) {.array_access,.field_access,.deref,.unwrap_optional,.call,.call_comma,.call_one,.call_one_comma=>return true,.bit_and,.bit_or,.bit_xor,.shr=>return !isAsBuiltinCallNode(tree,u),.sub_wrap,.add_wrap=>{const bl,const br=tree.nodeData(u).node_and_node;return !isAsBuiltinCallNode(tree,u) and !isAsBuiltinCallNode(tree,bl) and !isAsBuiltinCallNode(tree,br);},.mul_wrap=>{const u_ty=exactStaticType(sem,u,0) orelse return false;if (!isUnsignedIntAtLeast2(u_ty)) return false;const bl,const br=tree.nodeData(u).node_and_node;if (isAsBuiltinCallNode(tree,u) or isAsBuiltinCallNode(tree,bl) or isAsBuiltinCallNode(tree,br)) return false;const blu=unwrapGrouped(tree,bl);const bru=unwrapGrouped(tree,br);const l_exact=if (exactStaticType(sem,blu,0)) |lty| std.mem.eql(u8,lty,u_ty) else false;
const r_exact=if (exactStaticType(sem,bru,0)) |rty| std.mem.eql(u8,rty,u_ty) else false;const l_ok=l_exact or (isNonNegLitNode(tree,blu) and fitsNonNegComptimeIntInType(tree,blu,u_ty));const r_ok=r_exact or (isNonNegLitNode(tree,bru) and fitsNonNegComptimeIntInType(tree,bru,u_ty));return (l_exact or r_exact) and l_ok and r_ok;},.mod=>{const bl,const br=tree.nodeData(u).node_and_node;const br_u=unwrapGrouped(tree,br);if (!isNonNegLitNode(tree,br_u)) return false;const d_val=parseNonNegIntOrCharLit(trimSrc(tree,br_u)) orelse return false;if (d_val==0) return false;const u_ty=exactStaticType(sem,u,0) orelse return false;if (!isUnsignedIntAtLeast2(u_ty)) return false;return !isAsBuiltinCallNode(tree,u) and !isAsBuiltinCallNode(tree,bl) and !isAsBuiltinCallNode(tree,br);},.sub=>{const bl,const br=tree.nodeData(u).node_and_node;const bl_u=unwrapGrouped(tree,bl);const br_u=unwrapGrouped(tree,br);if (!isNonNegLitNode(tree,br_u)) return false;const lit_v=parseNonNegIntOrCharLit(trimSrc(tree,br_u)) orelse return false;const bl_ty=exactStaticType(sem,bl_u,0) orelse return false;
if (!std.mem.eql(u8,bl_ty,"u8") and !std.mem.eql(u8,bl_ty,"u16")) return false;
const max_u=maxValueOfNarrowInt(bl_ty) orelse return false;if (z9(sem,u,bl_u,bl_ty)) |bnds| {if (bnds.lo>=lit_v and bnds.hi>=bnds.lo and (bnds.hi - lit_v)<=max_u) {return !isAsBuiltinCallNode(tree,u) and !isAsBuiltinCallNode(tree,bl) and !isAsBuiltinCallNode(tree,br);}}return false;
}, .@"if",.if_simple => {
if (tree.fullIf(u)) |fi_n| {if (fi_n.ast.else_expr.unwrap()) |el_n| {return !isAsBuiltinCallNode(tree,fi_n.ast.then_expr) and !isAsBuiltinCallNode(tree,el_n);}}return false;},.builtin_call,.builtin_call_comma,.builtin_call_two,.builtin_call_two_comma=>{var bbuf:[2]Ast.Node.Index=undefined;if (z283(tree,&bbuf,u)) |bc| {
if (std.mem.eql(u8,bc.name,"@as") and bc.params.len==2) return true;
if (std.mem.eql(u8,bc.name,"@intFromBool") and bc.params.len==1) return true;}
return false;},.identifier=>{const p_u=unwrapGrouped(tree,peer_node);const p_tag=tree.nodeTag(p_u);if (p_tag==.shl or p_tag==.shr or p_tag==.deref or p_tag==.unwrap_optional) return true;const s=tree.getNodeSource(u);if (sem.resolveIdent(tree.firstToken(u),s)) |ri| {if (!ri.shadowed) {if (isFloatType(sem.canonType(ri.decl.ty_str))) return true;if (ri.is_param and (p_tag==.identifier or p_tag==.field_access or p_tag==.array_access or p_tag==.builtin_call or p_tag==.builtin_call_two or p_tag==.builtin_call_comma or p_tag==.builtin_call_two_comma or ((p_tag==.bit_and or p_tag==.bit_or or p_tag==.bit_xor or p_tag==.add_wrap or p_tag==.sub_wrap or p_tag==.mul_wrap or p_tag==.add or p_tag==.sub or p_tag==.mul or p_tag==.div or p_tag==.mod) and z52(sem,p_u,0)==null))) return true;if (!ri.is_param) {
if (std.mem.indexOf(u8,ri.decl.init_str,"@min")!=null or std.mem.indexOf(u8,ri.decl.init_str,"@max")!=null) return false;
return true;}}}return false;},else=>return false,}}fn z112(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?struct {as_node:Ast.Node.Index,opt_ptr_ty:[]const u8,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return null;
if (!std.mem.eql(u8,bc.name,"@as") or bc.params.len!=2) return null;
const ty=sem.canonType(trimSrc(tree,bc.params[0]));
if (ty.len < 3 or ty[0]!='?' or (ty[1]!='*' and !std.mem.startsWith(u8,ty[1..],"[*"))) return null;
const val_u=unwrapGrouped(tree,bc.params[1]);
if (tree.nodeTag(val_u)==.identifier and std.mem.eql(u8,tree.getNodeSource(val_u),"null")) {
return .{ .as_node=u,.opt_ptr_ty=ty };}return null;}fn z170(ty_in:?[]const u8) bool {const ty=ty_in orelse return false;
const t=std.mem.trim(u8,ty," \t\r\n");
if (t.len < 2) return false;
if (t[0]=='*' or std.mem.startsWith(u8,t,"[*")) return true;
if (t[0]=='?' and t.len>=3 and (t[1]=='*' or std.mem.startsWith(u8,t[1..],"[*"))) return true;
return false;}fn z108(ty:[]const u8) ?struct { lo:i128,hi:i128 } {
if (std.mem.eql(u8,ty,"usize")) return .{ .lo=0,.hi=std.math.maxInt(u32) };
if (std.mem.eql(u8,ty,"isize")) return .{ .lo=std.math.minInt(i32),.hi=std.math.maxInt(i32) };
if (ty.len>=2 and ty[0]=='u') {
const b=std.fmt.parseInt(u8,ty[1..],10) catch return null;if (b < 1 or b > 64) return null;const hi:i128=if (b==64) std.math.maxInt(u64) else (@as(i128,1) << @intCast(b)) - 1;return .{ .lo=0,.hi=hi };}
if (ty.len>=2 and ty[0]=='i') {
const b=std.fmt.parseInt(u8,ty[1..],10) catch return null;if (b < 2 or b > 64) return null;const hi:i128=(@as(i128,1) << @intCast(b - 1)) - 1;const lo:i128=-hi - 1;return .{ .lo=lo,.hi=hi };}return null;}const ConstAsSubExprInfo=struct {val:i128,as_node:?Ast.Node.Index,lit_node:Ast.Node.Index,as_ty:[]const u8,};fn z52(sem:*const SemanticIndex,raw_node:Ast.Node.Index,depth:usize) ?ConstAsSubExprInfo {if (depth > 8) return null;const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);if (isNonNegLitNode(tree,u)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,u)) orelse return null;if (lv > std.math.maxInt(u64)) return null;
return .{ .val=@intCast(lv),.as_node=null,.lit_node=.root,.as_ty="" };}
if (tree.nodeTag(u)==.negation) {const sub=unwrapGrouped(tree,tree.nodeData(u).node);if (isNonNegLitNode(tree,sub)) {const lv=parseNonNegIntOrCharLit(trimSrc(tree,sub)) orelse return null;if (lv > std.math.maxInt(u64)) return null;
return .{ .val=-@as(i128,@intCast(lv)),.as_node=null,.lit_node=.root,.as_ty="" };}
if (isAsNonNegLit(sem,sub)) |al| {
if (!isAnyIntType(al.ty) or al.ty[0]!='i') return null;
const bnds=z108(al.ty) orelse return null;const lv=parseNonNegIntOrCharLit(trimSrc(tree,al.lit_node)) orelse return null;if (lv > std.math.maxInt(u64)) return null;const v:i128=-@as(i128,@intCast(lv));if (v < bnds.lo or v > bnds.hi) return null;return .{ .val=v,.as_node=al.as_node,.lit_node=al.lit_node,.as_ty=al.ty };}return null;}if (isAsNonNegLit(sem,u)) |al| {if (!isAnyIntType(al.ty)) return null;const bnds=z108(al.ty) orelse return null;const lv=parseNonNegIntOrCharLit(trimSrc(tree,al.lit_node)) orelse return null;if (lv > std.math.maxInt(u64)) return null;const v:i128=@intCast(lv);if (v < bnds.lo or v > bnds.hi) return null;return .{ .val=v,.as_node=al.as_node,.lit_node=al.lit_node,.as_ty=al.ty };}if (z111(sem,u)) |ac| {const bnds=z108(ac.ty) orelse return null;if (ac.val > std.math.maxInt(u64)) return null;const v:i128=@intCast(ac.val);if (v < bnds.lo or v > bnds.hi) return null;return .{ .val=v,.as_node=ac.as_node,.lit_node=ac.expr_node,.as_ty=ac.ty };}const tag=tree.nodeTag(u);if (tag==.add or tag==.sub or tag==.mul or tag==.bit_and or tag==.bit_or or tag==.bit_xor) {const lhs,const rhs=tree.nodeData(u).node_and_node;const l_info=z52(sem,lhs,depth + 1) orelse return null;
const r_info=z52(sem,rhs,depth + 1) orelse return null;if (l_info.as_node!=null and r_info.as_node!=null) return null;const comb_as=l_info.as_node orelse r_info.as_node;const comb_lit=if (l_info.as_node!=null) l_info.lit_node else r_info.lit_node;const comb_ty=if (l_info.as_node!=null) l_info.as_ty else r_info.as_ty;if ((tag==.bit_and or tag==.bit_or or tag==.bit_xor) and (l_info.val < 0 or r_info.val < 0)) return null;if (tag==.mul and (@abs(l_info.val) > std.math.maxInt(i64) or @abs(r_info.val) > std.math.maxInt(i64))) return null;const v:i128=switch (tag) {.add=>l_info.val + r_info.val,.sub=>l_info.val - r_info.val,.mul=>l_info.val * r_info.val,.bit_and=>l_info.val & r_info.val,.bit_or=>l_info.val | r_info.val,.bit_xor=>l_info.val ^ r_info.val,else=>unreachable,};if (comb_ty.len > 0) {const bnds=z108(comb_ty) orelse return null;if (v < bnds.lo or v > bnds.hi) return null;}return .{ .val=v,.as_node=comb_as,.lit_node=comb_lit,.as_ty=comb_ty };}return null;}fn z162(sem:*const SemanticIndex,raw_node:Ast.Node.Index) ?struct {neg_node:Ast.Node.Index,as_node:Ast.Node.Index,ty:[]const u8,lit_node:Ast.Node.Index,} {const tree=sem.tree;const u=unwrapGrouped(tree,raw_node);
if (tree.nodeTag(u)==.negation) {const sub=unwrapGrouped(tree,tree.nodeData(u).node);const al=isAsNonNegLit(sem,sub) orelse return null;if (isFloatType(al.ty)) {return .{ .neg_node=u,.as_node=al.as_node,.ty=al.ty,.lit_node=al.lit_node };}
if (al.ty.len>=2 and al.ty[0]=='i') {
const lv=parseNonNegIntOrCharLit(trimSrc(tree,al.lit_node)) orelse return null;const mv=z233(al.ty) orelse return null;if (lv<=mv) {return .{ .neg_node=u,.as_node=al.as_node,.ty=al.ty,.lit_node=al.lit_node };}}return null;}var bbuf:[2]Ast.Node.Index=undefined;const bc=z283(tree,&bbuf,u) orelse return null;
if (!std.mem.eql(u8,bc.name,"@as") or bc.params.len!=2) return null;
const ty=sem.canonType(trimSrc(tree,bc.params[0]));const inner=unwrapGrouped(tree,bc.params[1]);if (tree.nodeTag(inner)!=.negation) return null;const lit_n=unwrapGrouped(tree,tree.nodeData(inner).node);if (tree.nodeTag(lit_n)!=.number_literal) return null;if (isFloatType(ty)) {return .{ .neg_node=inner,.as_node=u,.ty=ty,.lit_node=inner };}
if (ty.len>=2 and ty[0]=='i') {
const lv=parseNonNegIntOrCharLit(trimSrc(tree,lit_n)) orelse return null;const mv=z233(ty) orelse return null;if (lv<=mv) {return .{ .neg_node=inner,.as_node=u,.ty=ty,.lit_node=inner };}}return null;}fn applyPeerAnchoredLitAndNarrowCmpPass(gpa:Allocator,current:*[:0]u8,cur_audit:*audit.AuditSummary,mask:RuleMask,rstats:*RuleStats,) !bool {if (!mask.has(.FA6_peer_anchored_lit_and_narrow_cmp_peel)) return false;var arena=std.heap.ArenaAllocator.init(gpa);defer arena.deinit();const a=arena.allocator();var tree=try Ast.parse(a,current.*,.{ .mode=.zig });if (tree.errors.len!=0) return false;const sem=try buildSemanticIndex(a,&tree);var peeled_nodes=try a.alloc(bool,tree.nodes.len);@memset(peeled_nodes,false);var edits:std.ArrayListUnmanaged(SpanEdit)=.empty;var local_fa6b:std.ArrayListUnmanaged(Fa6bSiteEntry)=.empty;var n_peer_lit:usize=0;var n_narrow_cmp:usize=0;var ni:u32=1;while (ni < tree.nodes.len) :(ni += 1) {const node:Ast.Node.Index=@enumFromInt(ni);const tag=tree.nodeTag(node);if (tag==.bit_not and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const not_sub33=unwrapGrouped(&tree,tree.nodeData(node).node);
const nsub_tag33=tree.nodeTag(not_sub33);if (nsub_tag33==.shl or nsub_tag33==.bit_or) {const nl33,const nr33=tree.nodeData(not_sub33).node_and_node;const nlu33=unwrapGrouped(&tree,nl33);const nru33=unwrapGrouped(&tree,nr33);var b_bf33:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bf33,nlu33)) |bc_bf33| {
if (std.mem.eql(u8,bc_bf33.name,"@as") and bc_bf33.params.len==2 and isNonNegLitNode(&tree,nru33)) {
const fty_bf33=sem.canonType(trimSrc(&tree,bc_bf33.params[0]));
if (std.mem.eql(u8,fty_bf33,"u8") or std.mem.eql(u8,fty_bf33,"u16") or std.mem.eql(u8,fty_bf33,"u32") or std.mem.eql(u8,fty_bf33,"u64")) {
const alit_n33=unwrapGrouped(&tree,bc_bf33.params[1]);if (isNonNegLitNode(&tree,alit_n33)) {
const w_bf33:u7=if (std.mem.eql(u8,fty_bf33,"u8")) 8 else if (std.mem.eql(u8,fty_bf33,"u16")) 16 else if (std.mem.eql(u8,fty_bf33,"u32")) 32 else 64;
const max_bf33:u128=(@as(u128,1) << @intCast(w_bf33)) - 1;const av33=parseNonNegIntOrCharLit(trimSrc(&tree,alit_n33)) orelse (max_bf33 + 1);const bv33=parseNonNegIntOrCharLit(trimSrc(&tree,nru33)) orelse (max_bf33 + 1);const ok_bf33=if (nsub_tag33==.shl)
(av33>=1 and av33<=max_bf33 and bv33 < w_bf33 and (av33 << @intCast(bv33))<=max_bf33)
else
(av33<=max_bf33 and bv33<=max_bf33);if (ok_bf33) {const out_bf33=z247(&tree,sem.parents,ni);const p_bf33=sem.parents[out_bf33];var anc_bf33=false;if (p_bf33!=0) {const pm_bf33:Ast.Node.Index=@enumFromInt(p_bf33);const pt_bf33=tree.nodeTag(pm_bf33);if (pt_bf33==.bit_and or pt_bf33==.bit_or or pt_bf33==.bit_xor) {const pl33,const pr33=tree.nodeData(pm_bf33).node_and_node;const peer_bf33=unwrapGrouped(&tree,if (@intFromEnum(pl33)==out_bf33) pr33 else pl33);if (!peeled_nodes[@intFromEnum(peer_bf33)] and !isAsBuiltinCallNode(&tree,peer_bf33) and !isDestInferredCastBuiltin(&tree,peer_bf33) and !z42(&tree,peer_bf33)) {if (exactStaticType(&sem,peer_bf33,0)) |pty_bf33| {anc_bf33=std.mem.eql(u8,pty_bf33,fty_bf33);}}} else if (pt_bf33==.assign_bit_and or pt_bf33==.assign_bit_or or pt_bf33==.assign_bit_xor) {const pl33,const pr33=tree.nodeData(pm_bf33).node_and_node;if (@intFromEnum(pr33)==out_bf33) {if (exactStaticType(&sem,unwrapGrouped(&tree,pl33),0)) |lty_bf33| {anc_bf33=std.mem.eql(u8,lty_bf33,fty_bf33);}}}}if (anc_bf33) {const raw_m33:u64=if (nsub_tag33==.shl)
@intCast(av33 << @intCast(bv33))
else
(@as(u64,@intCast(av33)) | @as(u64,@intCast(bv33)));const clr_m33:u64=(~raw_m33) & @as(u64,@intCast(max_bf33));const sp_bf33=nodeSpan(&tree,@enumFromInt(out_bf33));
const repl_bf33=try std.fmt.allocPrint(a,"0x{x}",.{clr_m33});
if (repl_bf33.len < (sp_bf33.end - sp_bf33.start)) {try edits.append(a,.{ .start=sp_bf33.start,.end=sp_bf33.end,.replacement=repl_bf33,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(nlu33)]=true;n_peer_lit += 1;continue;}}}}}}}}var b_bn34:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_bn34,not_sub33)) |bc_bn34| {
if (std.mem.eql(u8,bc_bn34.name,"@as") and bc_bn34.params.len==2) {
const fty34=sem.canonType(trimSrc(&tree,bc_bn34.params[0]));const lit_bn34=unwrapGrouped(&tree,bc_bn34.params[1]);if (isNonNegLitNode(&tree,lit_bn34)) {
if (std.mem.eql(u8,fty34,"u8") or std.mem.eql(u8,fty34,"u16") or std.mem.eql(u8,fty34,"u32")) {
const w34:u7=if (std.mem.eql(u8,fty34,"u8")) 8 else if (std.mem.eql(u8,fty34,"u16")) 16 else 32;
const max34:u128=(@as(u128,1) << @intCast(w34)) - 1;if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_bn34))) |lv34| {const out_bn34=z247(&tree,sem.parents,ni);const p_bn34=sem.parents[out_bn34];if (lv34>=1 and lv34<=max34 and p_bn34!=0) {const pm34:Ast.Node.Index=@enumFromInt(p_bn34);const pt34=tree.nodeTag(pm34);var anc34=false;if (pt34==.bit_and or pt34==.bit_or or pt34==.bit_xor) {const pl34,const pr34=tree.nodeData(pm34).node_and_node;const peer34=unwrapGrouped(&tree,if (@intFromEnum(pl34)==out_bn34) pr34 else pl34);if (!peeled_nodes[@intFromEnum(peer34)] and !isAsBuiltinCallNode(&tree,peer34) and !isDestInferredCastBuiltin(&tree,peer34) and !z42(&tree,peer34)) {if (exactStaticType(&sem,peer34,0)) |pty34| {anc34=std.mem.eql(u8,pty34,fty34);}}} else if (pt34==.assign_bit_and or pt34==.assign_bit_or or pt34==.assign_bit_xor) {const pl34,const pr34=tree.nodeData(pm34).node_and_node;if (@intFromEnum(pr34)==out_bn34) {if (exactStaticType(&sem,unwrapGrouped(&tree,pl34),0)) |lty34| {anc34=std.mem.eql(u8,lty34,fty34);}}} else if (pt34==.builtin_call or pt34==.builtin_call_comma or pt34==.builtin_call_two or pt34==.builtin_call_two_comma) {var b_at35:[2]Ast.Node.Index=undefined;
if (z283(&tree,&b_at35,pm34)) |bc_at35| {
if (std.mem.eql(u8,bc_at35.name,"@atomicRmw") and bc_at35.params.len==5 and @intFromEnum(bc_at35.params[3])==out_bn34) {
anc34=std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_at35.params[0])),fty34);
} else if (std.mem.eql(u8,bc_at35.name,"@atomicStore") and bc_at35.params.len==4 and @intFromEnum(bc_at35.params[2])==out_bn34) {
anc34=std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_at35.params[0])),fty34);}}}if (anc34) {const clr34:u32=@intCast((~lv34) & max34);const sp34=nodeSpan(&tree,@enumFromInt(out_bn34));
const repl34=try std.fmt.allocPrint(a,"0x{x}",.{clr34});
if (repl34.len < (sp34.end - sp34.start)) {try edits.append(a,.{ .start=sp34.start,.end=sp34.end,.replacement=repl34,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(not_sub33)]=true;n_peer_lit += 1;continue;}}} else if (lv34==0 and w34==32 and p_bn34!=0) {const pm34:Ast.Node.Index=@enumFromInt(p_bn34);const pt34=tree.nodeTag(pm34);var ok_all1=false;if (pt34==.simple_var_decl or pt34==.local_var_decl or pt34==.aligned_var_decl or pt34==.global_var_decl or pt34==.assign) {if (z60(&sem,out_bn34)) |s34| {
if (s34.kind!=.outer_as_branch and std.mem.eql(u8,s34.ty,"u32")) ok_all1=true;}
} else if (pt34==.@"if" or pt34==.if_simple) {
if (tree.fullIf(pm34)) |fi34| {if (fi34.ast.else_expr.unwrap()) |el34| {const is_th=(@intFromEnum(unwrapGrouped(&tree,fi34.ast.then_expr))==ni or @intFromEnum(fi34.ast.then_expr)==out_bn34);const is_el=(@intFromEnum(unwrapGrouped(&tree,el34))==ni or @intFromEnum(el34)==out_bn34);if (is_th or is_el) {const out_if34=z247(&tree,sem.parents,p_bn34);const pp34=sem.parents[out_if34];if (pp34!=0) {const ppt34=tree.nodeTag(@enumFromInt(pp34));if (ppt34==.simple_var_decl or ppt34==.local_var_decl or ppt34==.aligned_var_decl or ppt34==.global_var_decl or ppt34==.assign) {if (z60(&sem,out_if34)) |sif34| {
if (sif34.kind!=.outer_as_branch and std.mem.eql(u8,sif34.ty,"u32")) ok_all1=true;}}}}}}
} else if (pt34==.equal_equal or pt34==.bang_equal) {const pl34,const pr34=tree.nodeData(pm34).node_and_node;const peer34=unwrapGrouped(&tree,if (@intFromEnum(pl34)==out_bn34) pr34 else pl34);if (!peeled_nodes[@intFromEnum(peer34)] and !isAsBuiltinCallNode(&tree,peer34) and !isDestInferredCastBuiltin(&tree,peer34) and !z42(&tree,peer34)) {if (exactStaticType(&sem,peer34,0)) |pty34| {
if (std.mem.eql(u8,pty34,"u32")) ok_all1=true;}}}
if (ok_all1) {const sp34=nodeSpan(&tree,@enumFromInt(out_bn34));
const repl34="0xffffffff";
if (repl34.len < (sp34.end - sp34.start)) {try edits.append(a,.{ .start=sp34.start,.end=sp34.end,.replacement=repl34,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(not_sub33)]=true;n_peer_lit += 1;continue;}}}}}}}}}if (tag==.sub_wrap and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const us_l33,const us_r33=tree.nodeData(node).node_and_node;const us_lu33=unwrapGrouped(&tree,us_l33);const us_ru33=unwrapGrouped(&tree,us_r33);if (tree.nodeTag(us_lu33)==.bit_not and isNonNegLitNode(&tree,us_ru33)) {var b_us33:[2]Ast.Node.Index=undefined;const not_arg33=unwrapGrouped(&tree,tree.nodeData(us_lu33).node);if (z283(&tree,&b_us33,not_arg33)) |bc_us33| {
if (std.mem.eql(u8,bc_us33.name,"@as") and bc_us33.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_us33.params[0])),"usize")) {
const z_n33=unwrapGrouped(&tree,bc_us33.params[1]);if (isNonNegLitNode(&tree,z_n33) and (parseNonNegIntOrCharLit(trimSrc(&tree,z_n33)) orelse 1)==0) {const kv_us33=parseNonNegIntOrCharLit(trimSrc(&tree,us_ru33)) orelse 0;if (kv_us33>=1 and kv_us33<=0xFFFF_FFFF) {const out_us33=z247(&tree,sem.parents,ni);const p_us33=sem.parents[out_us33];const use_outer33=if (p_us33!=0) blk_u33:{const pt_u33=tree.nodeTag(@enumFromInt(p_us33));break :blk_u33 (pt_u33==.greater_than or pt_u33==.greater_or_equal or pt_u33==.less_than or pt_u33==.less_or_equal or pt_u33==.equal_equal or pt_u33==.bang_equal);} else false;const sp_us33=if (use_outer33) nodeSpan(&tree,@enumFromInt(out_us33)) else nodeSpan(&tree,node);
const repl_us33=try std.fmt.allocPrint(a,"~@as(usize, {s})",.{trimSrc(&tree,us_ru33)});
try edits.append(a,.{ .start=sp_us33.start,.end=sp_us33.end,.replacement=repl_us33,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}}}if (tree.nodeTag(us_lu33)==.bit_not and !isNonNegLitNode(&tree,us_ru33) and !isAsBuiltinCallNode(&tree,us_ru33) and !isDestInferredCastBuiltin(&tree,us_ru33) and !z42(&tree,us_ru33) and z172(&sem,us_ru33)) {const na_69=unwrapGrouped(&tree,tree.nodeData(us_lu33).node);var b_ones69:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ones69,na_69)) |bc_ones69| {
if (std.mem.eql(u8,bc_ones69.name,"@as") and bc_ones69.params.len==2) {
const uty_69=sem.canonType(trimSrc(&tree,bc_ones69.params[0]));const zn_69=unwrapGrouped(&tree,bc_ones69.params[1]);
if ((std.mem.eql(u8,uty_69,"u8") or std.mem.eql(u8,uty_69,"u16") or std.mem.eql(u8,uty_69,"u32") or std.mem.eql(u8,uty_69,"u64") or std.mem.eql(u8,uty_69,"usize")) and isNonNegLitNode(&tree,zn_69) and (parseNonNegIntOrCharLit(trimSrc(&tree,zn_69)) orelse 1)==0) {
if (exactStaticType(&sem,us_ru33,0)) |rty_69| {if (std.mem.eql(u8,rty_69,uty_69) and !peeled_nodes[@intFromEnum(us_ru33)]) {const out_69=z247(&tree,sem.parents,ni);const p_69=sem.parents[out_69];const pt_69:?Ast.Node.Tag=if (p_69!=0) tree.nodeTag(@enumFromInt(p_69)) else null;
const unwrap_outer_ok=if (pt_69) |pt| (isComparisonTagV29(pt) or pt==.assign or pt==.@"return" or pt==.local_var_decl or pt==.simple_var_decl or pt==.aligned_var_decl) else false;
const sp_69=if (unwrap_outer_ok) nodeSpan(&tree,@enumFromInt(out_69)) else nodeSpan(&tree,node);const rtag_69=tree.nodeTag(us_ru33);const r_atom_69=(rtag_69==.identifier or rtag_69==.field_access or rtag_69==.array_access or rtag_69==.deref or rtag_69==.unwrap_optional);const repl_69=if (r_atom_69)
try std.fmt.allocPrint(a,"~{s}",.{trimSrc(&tree,us_ru33)})
else
try std.fmt.allocPrint(a,"~({s})",.{trimSrc(&tree,us_ru33)});
if (repl_69.len < (sp_69.end - sp_69.start)) {try edits.append(a,.{ .start=sp_69.start,.end=sp_69.end,.replacement=repl_69,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(na_69)]=true;peeled_nodes[@intFromEnum(us_ru33)]=true;n_peer_lit += 1;continue;}}}}}}}if (z240(&sem,us_lu33)) |sz_mm70| {if (isAsNonNegLit(&sem,us_ru33)) |al_sz70| {
if (std.mem.eql(u8,al_sz70.ty,"usize")) {
const kv_sz70=parseNonNegIntOrCharLit(trimSrc(&tree,al_sz70.lit_node)) orelse 0;if (kv_sz70>=1 and kv_sz70<=sz_mm70.min_b and sz_mm70.max_b<=0x10_0000) {const out_sz70=z247(&tree,sem.parents,ni);const p_sz70=sem.parents[out_sz70];if (p_sz70!=0) {const pm_sz70:Ast.Node.Index=@enumFromInt(p_sz70);const pt_sz70=tree.nodeTag(pm_sz70);if (pt_sz70==.bit_and or pt_sz70==.bit_or or pt_sz70==.bit_xor or pt_sz70==.add_wrap or pt_sz70==.sub_wrap) {const bl70,const br70=tree.nodeData(pm_sz70).node_and_node;const peer70=unwrapGrouped(&tree,if (@intFromEnum(bl70)==out_sz70) br70 else bl70);if (!peeled_nodes[@intFromEnum(peer70)] and !isAsBuiltinCallNode(&tree,peer70) and !isDestInferredCastBuiltin(&tree,peer70) and !z42(&tree,peer70)) {if (exactStaticType(&sem,peer70,0)) |pty70| {
if (std.mem.eql(u8,pty70,"usize")) {
const sp_sz70=nodeSpan(&tree,@enumFromInt(out_sz70));
const repl_sz70=try std.fmt.allocPrint(a,"({s} - {s})",.{ trimSrc(&tree,us_lu33),trimSrc(&tree,al_sz70.lit_node) });
if (repl_sz70.len < (sp_sz70.end - sp_sz70.start)) {try edits.append(a,.{ .start=sp_sz70.start,.end=sp_sz70.end,.replacement=repl_sz70,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(al_sz70.as_node)]=true;peeled_nodes[@intFromEnum(peer70)]=true;n_peer_lit += 1;continue;}}}}}}}}}}if (tree.nodeTag(us_lu33)==.shl and isNonNegLitNode(&tree,us_ru33) and (parseNonNegIntOrCharLit(trimSrc(&tree,us_ru33)) orelse 0)==1) {const shl_l35,const shl_r35=tree.nodeData(us_lu33).node_and_node;const shl_lu35=unwrapGrouped(&tree,shl_l35);const shl_ru35=unwrapGrouped(&tree,shl_r35);var b_pm35:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pm35,shl_lu35)) |bc_pm35| {
if (std.mem.eql(u8,bc_pm35.name,"@as") and bc_pm35.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_pm35.params[0])),"u64") and isNonNegLitNode(&tree,shl_ru35)) {
const one_n35=unwrapGrouped(&tree,bc_pm35.params[1]);if (isNonNegLitNode(&tree,one_n35) and (parseNonNegIntOrCharLit(trimSrc(&tree,one_n35)) orelse 0)==1) {if (parseNonNegIntOrCharLit(trimSrc(&tree,shl_ru35))) |k35| {const out_pm35=z247(&tree,sem.parents,ni);
if (k35>=1 and k35<=63 and hasConcreteFixedPeerOrAssignLhsV35(&sem,peeled_nodes,out_pm35,"u64",false)) {
const mval35:u64=(@as(u64,1) << @intCast(k35)) - 1;const sp_pm35=nodeSpan(&tree,@enumFromInt(out_pm35));
const repl_pm35=try std.fmt.allocPrint(a,"0x{x}",.{mval35});
if (repl_pm35.len < (sp_pm35.end - sp_pm35.start)) {try edits.append(a,.{ .start=sp_pm35.start,.end=sp_pm35.end,.replacement=repl_pm35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(shl_lu35)]=true;n_peer_lit += 1;continue;}}}}}}}if (isNonNegLitNode(&tree,us_ru33)) {var b_sw73:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sw73,us_lu33)) |bc_sw73| {
if (std.mem.eql(u8,bc_sw73.name,"@as") and bc_sw73.params.len==2 and isUnsignedIntAtLeast2(sem.canonType(trimSrc(&tree,bc_sw73.params[0])))) {
const id_sw73=unwrapGrouped(&tree,bc_sw73.params[1]);if (tree.nodeTag(id_sw73)==.identifier) {const out_sw73=z247(&tree,sem.parents,ni);const p_sw73=sem.parents[out_sw73];if (p_sw73!=0 and tree.nodeTag(@enumFromInt(p_sw73))==.array_access) {const arr_l73,const arr_i73=tree.nodeData(@enumFromInt(p_sw73)).node_and_node;_=arr_l73;if (@intFromEnum(arr_i73)==out_sw73) {if (parseNonNegIntOrCharLit(trimSrc(&tree,us_ru33))) |kv_sw73| {if (kv_sw73<=255) {const c_nm73=tree.getNodeSource(id_sw73);if (z46(&sem,node,c_nm73)) |bnds73| {if (bnds73.has_lo and bnds73.lo>=kv_sw73) {const sp_sw73=nodeSpan(&tree,node);
const repl_sw73=try std.fmt.allocPrint(a,"{s} - {s}",.{ c_nm73,trimSrc(&tree,us_ru33) });
if (repl_sw73.len < (sp_sw73.end - sp_sw73.start)) {try edits.append(a,.{ .start=sp_sw73.start,.end=sp_sw73.end,.replacement=repl_sw73,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(us_lu33)]=true;n_peer_lit += 1;continue;}}}}}}}}}}}}if (tag==.shr and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const sr_l35,const sr_r35=tree.nodeData(node).node_and_node;const sr_lu35=unwrapGrouped(&tree,sr_l35);const sr_ru35=unwrapGrouped(&tree,sr_r35);if (tree.nodeTag(sr_lu35)==.bit_not and isNonNegLitNode(&tree,sr_ru35)) {var b_sr35:[2]Ast.Node.Index=undefined;const na_sr35=unwrapGrouped(&tree,tree.nodeData(sr_lu35).node);if (z283(&tree,&b_sr35,na_sr35)) |bc_sr35| {
if (std.mem.eql(u8,bc_sr35.name,"@as") and bc_sr35.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sr35.params[0])),"u64")) {
const zn_sr35=unwrapGrouped(&tree,bc_sr35.params[1]);if (isNonNegLitNode(&tree,zn_sr35) and (parseNonNegIntOrCharLit(trimSrc(&tree,zn_sr35)) orelse 1)==0) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sr_ru35))) |ksr35| {const out_sr35=z247(&tree,sem.parents,ni);
if (ksr35>=4 and ksr35<=63 and hasConcreteFixedPeerOrAssignLhsV35(&sem,peeled_nodes,out_sr35,"u64",true)) {
const mval_sr35:u64=(~@as(u64,0)) >> @intCast(ksr35);const sp_sr35=nodeSpan(&tree,@enumFromInt(out_sr35));
const repl_sr35=try std.fmt.allocPrint(a,"0x{x}",.{mval_sr35});
if (repl_sr35.len < (sp_sr35.end - sp_sr35.start)) {try edits.append(a,.{ .start=sp_sr35.start,.end=sp_sr35.end,.replacement=repl_sr35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(na_sr35)]=true;n_peer_lit += 1;continue;}}}}}}}}if ((tag==.add_wrap or tag==.mul_wrap or tag==.sub_wrap) and !peeled_nodes[ni] and !isInsideTypeOf(&tree,sem.parents,ni) and !z136(&sem,node)) {const op_tok79=tree.nodeMainToken(node);const op_s79=tree.tokens.items(.start)[op_tok79];const op_sl79=tree.tokenSlice(op_tok79);const op_e79=op_s79 + op_sl79.len;if (op_sl79.len==2 and !z50(edits.items,op_s79,op_e79)) {const ok79=if (tag==.sub_wrap)
(z188(&sem,node) or z193(&sem,ni))
else
z192(&sem,ni,tag==.mul_wrap);if (ok79) {
const rep_op79:[]const u8=if (tag==.mul_wrap) "*" else if (tag==.add_wrap) "+" else "-";
try edits.append(a,.{ .start=op_s79,.end=op_e79,.replacement=try a.dupe(u8,rep_op79),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}if (tag==.assign_add_wrap and !peeled_nodes[ni] and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z181(&sem,node) or z183(&sem,node) or z197(&sem,node) or z179(&sem,node) or z185(&sem,node)) {const il75c,const ir75c=tree.nodeData(node).node_and_node;const sp75c=nodeSpan(&tree,node);
const rp75c=try std.fmt.allocPrint(a,"{s} += {s}",.{ trimSrc(&tree,il75c),trimSrc(&tree,ir75c) });
if (rp75c.len < (sp75c.end - sp75c.start)) {try edits.append(a,.{ .start=sp75c.start,.end=sp75c.end,.replacement=rp75c,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}if (tag==.assign_sub_wrap and !peeled_nodes[ni] and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z190(&sem,node) or z186(&sem,node) or z194(&sem,node)) {const dl76c,const dr76c=tree.nodeData(node).node_and_node;const sp76c=nodeSpan(&tree,node);
const rp76c=try std.fmt.allocPrint(a,"{s} -= {s}",.{ trimSrc(&tree,dl76c),trimSrc(&tree,dr76c) });
if (rp76c.len < (sp76c.end - sp76c.start)) {try edits.append(a,.{ .start=sp76c.start,.end=sp76c.end,.replacement=rp76c,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}if (tag==.assign_mul_wrap and !peeled_nodes[ni] and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z180(&sem,node)) {const ml50,const mr50=tree.nodeData(node).node_and_node;const sp50=nodeSpan(&tree,node);
const rp50=try std.fmt.allocPrint(a,"{s} *= {s}",.{ trimSrc(&tree,ml50),trimSrc(&tree,mr50) });
if (rp50.len < (sp50.end - sp50.start)) {try edits.append(a,.{ .start=sp50.start,.end=sp50.end,.replacement=rp50,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}if ((tag==.mul_wrap or tag==.add_wrap or tag==.sub_wrap) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const ma_l35,const ma_r35=tree.nodeData(node).node_and_node;const ma_lu35=unwrapGrouped(&tree,ma_l35);const ma_ru35=unwrapGrouped(&tree,ma_r35);if (tag==.sub_wrap and !peeled_nodes[ni] and !z136(&sem,node)) {if (z188(&sem,node)) {const sp77b=nodeSpan(&tree,node);
const rp77b=try std.fmt.allocPrint(a,"{s} - {s}",.{ trimSrc(&tree,ma_l35),trimSrc(&tree,ma_r35) });
if (rp77b.len < (sp77b.end - sp77b.start)) {try edits.append(a,.{ .start=sp77b.start,.end=sp77b.end,.replacement=rp77b,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}if ((tag==.add_wrap or tag==.mul_wrap) and !peeled_nodes[ni] and !z136(&sem,node) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const is_mul74=(tag==.mul_wrap);
const op_s74:[]const u8=if (is_mul74) "*" else "+";
const r_lit74=isNonNegLitNode(&tree,ma_ru35);const l_lit74=isNonNegLitNode(&tree,ma_lu35);if (r_lit74 or l_lit74) {const exp_u74=if (r_lit74) ma_lu35 else ma_ru35;const lit_u74=if (r_lit74) ma_ru35 else ma_lu35;if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_u74))) |kv74| {if (z182(&sem,ni,is_mul74,exp_u74,kv74) or z187(&sem,ni,is_mul74,exp_u74,kv74)) {const sp77c=nodeSpan(&tree,node);
const rp77c=try std.fmt.allocPrint(a,"{s} {s} {s}",.{ trimSrc(&tree,ma_l35),op_s74,trimSrc(&tree,ma_r35) });
if (rp77c.len < (sp77c.end - sp77c.start)) {try edits.append(a,.{ .start=sp77c.start,.end=sp77c.end,.replacement=rp77c,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}const etag74=tree.nodeTag(exp_u74);if (etag74==.shr and !z152(&tree,sem.parents,ni)) {const sh_l74,const sh_r74=tree.nodeData(exp_u74).node_and_node;const sh_lu74=unwrapGrouped(&tree,sh_l74);const sh_ru74=unwrapGrouped(&tree,sh_r74);const sh_ltag74=tree.nodeTag(sh_lu74);if ((sh_ltag74==.identifier or sh_ltag74==.field_access or sh_ltag74==.array_access) and
isNonNegLitNode(&tree,sh_ru74) and z173(&sem,sh_lu74)){if (parseNonNegIntOrCharLit(trimSrc(&tree,sh_ru74))) |sv74| {if (exactStaticType(&sem,sh_lu74,0)) |uty74b| {if (z78(uty74b,is_mul74,sv74,kv74)) {const sp74b=nodeSpan(&tree,node);
const rp74b=try std.fmt.allocPrint(a,"{s} {s} {s}",.{ trimSrc(&tree,ma_l35),op_s74,trimSrc(&tree,ma_r35) });
if (rp74b.len < (sp74b.end - sp74b.start)) {try edits.append(a,.{ .start=sp74b.start,.end=sp74b.end,.replacement=rp74b,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}}}} else if (etag74==.bit_and and !z152(&tree,sem.parents,ni)) {const an_l74,const an_r74=tree.nodeData(exp_u74).node_and_node;const an_lu74=unwrapGrouped(&tree,an_l74);const an_ru74=unwrapGrouped(&tree,an_r74);const mr74=isNonNegLitNode(&tree,an_ru74);const ml74=isNonNegLitNode(&tree,an_lu74);if (mr74 or ml74) {const vx74=if (mr74) an_lu74 else an_ru74;const mn74=if (mr74) an_ru74 else an_lu74;const vtag74=tree.nodeTag(vx74);if ((vtag74==.identifier or vtag74==.field_access or vtag74==.array_access) and z173(&sem,vx74)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mn74))) |mv74| {if (exactStaticType(&sem,vx74,0)) |uty74c| {if (z77(uty74c,is_mul74,mv74,kv74)) {const sp74c=nodeSpan(&tree,node);
const rp74c=try std.fmt.allocPrint(a,"{s} {s} {s}",.{ trimSrc(&tree,ma_l35),op_s74,trimSrc(&tree,ma_r35) });
if (rp74c.len < (sp74c.end - sp74c.start)) {try edits.append(a,.{ .start=sp74c.start,.end=sp74c.end,.replacement=rp74c,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}}}}} else if (tag==.mul_wrap and r_lit74 and !z150(&tree,sem.parents,ni)) {const out_mw75=z247(&tree,sem.parents,ni);const p_mw75=sem.parents[out_mw75];const ptag_mw75=if (p_mw75!=0) tree.nodeTag(@enumFromInt(p_mw75)) else .root;if (ptag_mw75!=.bit_and and ptag_mw75!=.div and ptag_mw75!=.mod) {var b_wm75:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_wm75,exp_u74)) |bc_wm75| {
if (std.mem.eql(u8,bc_wm75.name,"@as") and bc_wm75.params.len==2 and !peeled_nodes[@intFromEnum(exp_u74)]) {
const wt75=sem.canonType(trimSrc(&tree,bc_wm75.params[0]));const xn75=unwrapGrouped(&tree,bc_wm75.params[1]);const xtag75=tree.nodeTag(xn75);if ((xtag75==.identifier or xtag75==.field_access or xtag75==.array_access) and
!z42(&tree,xn75) and z173(&sem,xn75)){if (exactStaticType(&sem,xn75,0)) |nt75| {if (z76(wt75,nt75,kv74)) {const sp75b=nodeSpan(&tree,node);
const rp75b=try std.fmt.allocPrint(a,"{s} * {s}",.{ trimSrc(&tree,ma_l35),trimSrc(&tree,ma_r35) });
if (rp75b.len < (sp75b.end - sp75b.start)) {try edits.append(a,.{ .start=sp75b.start,.end=sp75b.end,.replacement=rp75b,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}}}}}} else if (tag==.add_wrap) {const ox74=z247(&tree,sem.parents,ni);const p_xw74=sem.parents[ox74];if (p_xw74!=0 and tree.nodeTag(@enumFromInt(p_xw74))==.bit_xor) {var b_xw74:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_xw74,exp_u74)) |bc_xw74| {
if (std.mem.eql(u8,bc_xw74.name,"@as") and bc_xw74.params.len==2 and !peeled_nodes[@intFromEnum(exp_u74)]) {
const wt74=sem.canonType(trimSrc(&tree,bc_xw74.params[0]));
const max_w74:?u128=if (std.mem.eql(u8,wt74,"u32")) 0xFFFF_FFFF else if (std.mem.eql(u8,wt74,"u64")) 0xFFFF_FFFF_FFFF_FFFF else null;
if (max_w74) |mw74| {const x_nar74=unwrapGrouped(&tree,bc_xw74.params[1]);if (z173(&sem,x_nar74)) {if (exactStaticType(&sem,x_nar74,0)) |nt74| {
const max_n74:?u128=if (std.mem.eql(u8,nt74,"u8"))
0xFF
else if (std.mem.eql(u8,nt74,"u16"))
0xFFFF
else if (std.mem.eql(u8,wt74,"u64") and std.mem.eql(u8,nt74,"u32"))
0xFFFF_FFFF
else
null;if (max_n74) |mn74| {if ((std.math.add(u128,mn74,kv74) catch (mw74 + 1))<=mw74) {const sx74=nodeSpan(&tree,node);
const rx74=try std.fmt.allocPrint(a,"{s} + {s}",.{ trimSrc(&tree,ma_l35),trimSrc(&tree,ma_r35) });
if (rx74.len < (sx74.end - sx74.start)) {try edits.append(a,.{ .start=sx74.start,.end=sx74.end,.replacement=rx74,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}}}}}}}}}}}if (isNonNegLitNode(&tree,ma_ru35)) {var b_ma35:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_ma35,ma_lu35)) |bc_ma35| {
if (std.mem.eql(u8,bc_ma35.name,"@as") and bc_ma35.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_ma35.params[0])),"u32")) {
const alit_ma35=unwrapGrouped(&tree,bc_ma35.params[1]);if (isNonNegLitNode(&tree,alit_ma35)) {const av_ma35=parseNonNegIntOrCharLit(trimSrc(&tree,alit_ma35)) orelse 0x1_0000_0000;const bv_ma35=parseNonNegIntOrCharLit(trimSrc(&tree,ma_ru35)) orelse 0x1_0000_0000;const out_ma35=z247(&tree,sem.parents,ni);
if (av_ma35<=0xFFFF_FFFF and bv_ma35<=0xFFFF_FFFF and (hasConcreteFixedPeerOrAssignLhsV35(&sem,peeled_nodes,out_ma35,"u32",true) or hasConcreteFixedPeerOrAssignLhsV35(&sem,peeled_nodes,out_ma35,"u64",true) or hasConcreteFixedPeerOrAssignLhsV35(&sem,peeled_nodes,out_ma35,"usize",true))) {
const a32:u32=@intCast(av_ma35);const b32:u32=@intCast(bv_ma35);const res32:u32=if (tag==.mul_wrap) (a32 *% b32) else if (tag==.add_wrap) (a32 +% b32) else (a32 -% b32);const sp_ma35=nodeSpan(&tree,@enumFromInt(out_ma35));
const repl_ma35=try std.fmt.allocPrint(a,"0x{x}",.{res32});
if (repl_ma35.len < (sp_ma35.end - sp_ma35.start)) {try edits.append(a,.{ .start=sp_ma35.start,.end=sp_ma35.end,.replacement=repl_ma35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(ma_lu35)]=true;n_peer_lit += 1;continue;}}}}}}if (tag==.mul_wrap and z121(&sem,ma_ru35)) {var b_sz69:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_sz69,ma_lu35)) |bc_sz69| {
if (std.mem.eql(u8,bc_sz69.name,"@as") and bc_sz69.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sz69.params[0])),"usize")) {
const kl_sz69=unwrapGrouped(&tree,bc_sz69.params[1]);if (isNonNegLitNode(&tree,kl_sz69)) {const kv_sz69=parseNonNegIntOrCharLit(trimSrc(&tree,kl_sz69)) orelse 0;if (kv_sz69>=1 and kv_sz69<=1024) {const out_sz69=z247(&tree,sem.parents,ni);const p_sz69=sem.parents[out_sz69];if (p_sz69!=0) {const pm_sz69:Ast.Node.Index=@enumFromInt(p_sz69);const pt_sz69=tree.nodeTag(pm_sz69);var assign_ok69=false;var bin_ok69=false;var peer_mark69:?Ast.Node.Index=null;if (pt_sz69==.assign_add or pt_sz69==.assign_sub or pt_sz69==.assign_add_wrap or pt_sz69==.assign_sub_wrap) {const al69,const ar69=tree.nodeData(pm_sz69).node_and_node;if (@intFromEnum(ar69)==out_sz69) {if (exactStaticType(&sem,unwrapGrouped(&tree,al69),0)) |lty69| {
assign_ok69=std.mem.eql(u8,lty69,"usize") or isManyItemPtrType(lty69);}}
} else if (pt_sz69==.add_wrap or pt_sz69==.sub_wrap or pt_sz69==.add or pt_sz69==.sub or isComparisonTagV29(pt_sz69)) {const bl69,const br69=tree.nodeData(pm_sz69).node_and_node;const peer69=unwrapGrouped(&tree,if (@intFromEnum(bl69)==out_sz69) br69 else bl69);if (!peeled_nodes[@intFromEnum(peer69)] and !isDestInferredCastBuiltin(&tree,peer69) and !z42(&tree,peer69)) {if (exactStaticType(&sem,peer69,0)) |pty69| {
if (std.mem.eql(u8,pty69,"usize")) {
bin_ok69=true;peer_mark69=peer69;}}}}if (assign_ok69 or bin_ok69) {const sp_sz69=nodeSpan(&tree,@enumFromInt(out_sz69));const repl_sz69=if (assign_ok69)
try std.fmt.allocPrint(a,"{s} * {s}",.{ trimSrc(&tree,kl_sz69),trimSrc(&tree,ma_ru35) })
else
try std.fmt.allocPrint(a,"({s} * {s})",.{ trimSrc(&tree,kl_sz69),trimSrc(&tree,ma_ru35) });
if (repl_sz69.len < (sp_sz69.end - sp_sz69.start)) {try edits.append(a,.{ .start=sp_sz69.start,.end=sp_sz69.end,.replacement=repl_sz69,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(ma_lu35)]=true;if (peer_mark69) |pmk| peeled_nodes[@intFromEnum(pmk)]=true;n_peer_lit += 1;continue;}}}}}}}}}if ((tag==.less_than or tag==.greater_than) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node) and z125(&tree,sem.parents,ni)) {const cb_l33,const cb_r33=tree.nodeData(node).node_and_node;const cb_lu33=unwrapGrouped(&tree,cb_l33);const cb_ru33=unwrapGrouped(&tree,cb_r32_or_33:{ break :cb_r32_or_33 cb_r33;});if (isNonNegLitNode(&tree,cb_ru33)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,cb_ru33))) |kv_cb33| {var b_cb1:[2]Ast.Node.Index=undefined;var b_cb2:[2]Ast.Node.Index=undefined;if (tag==.less_than and tree.nodeTag(cb_lu33)==.sub_wrap and kv_cb33>=1 and kv_cb33<=0x8000_0000) {const swl33,const swr33=tree.nodeData(cb_lu33).node_and_node;const swlu33=unwrapGrouped(&tree,swl33);const swru33=unwrapGrouped(&tree,swr33);if (isNonNegLitNode(&tree,swru33)) {
if (parseNonNegIntOrCharLit(trimSrc(&tree,swru33))) |lo_cb33| {if (lo_cb33>=1 and (lo_cb33 + kv_cb33)<=0x8000_0000) {if (z283(&tree,&b_cb1,swlu33)) |bc_cb1| {
if (std.mem.eql(u8,bc_cb1.name,"@as") and bc_cb1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_cb1.params[0])),"u32")) {
if (z283(&tree,&b_cb2,unwrapGrouped(&tree,bc_cb1.params[1]))) |bc_cb2| {
if (std.mem.eql(u8,bc_cb2.name,"@bitCast") and bc_cb2.params.len==1) {
const id_cb33=unwrapGrouped(&tree,bc_cb2.params[0]);if (z202(&sem,node,id_cb33)) {const id_s33=tree.getNodeSource(id_cb33);const hi_s33=try z86(a,trimSrc(&tree,swru33),lo_cb33 + kv_cb33 - 1);const sp_cb33=nodeSpan(&tree,node);
const repl_cb33=try std.fmt.allocPrint(a,"(({s} >= {s}) and ({s} <= {s}))",.{ id_s33,trimSrc(&tree,swru33),id_s33,hi_s33 });
try edits.append(a,.{ .start=sp_cb33.start,.end=sp_cb33.end,.replacement=repl_cb33,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}if (kv_cb33<=256 and lo_cb33<=255 and (lo_cb33 + kv_cb33)<=256) {var lb_id34:?Ast.Node.Index=z226(&sem,node,swlu33);var or_lit_src34:?[]const u8=null;if (lb_id34==null and tree.nodeTag(swlu33)==.bit_or) {const ol34,const or34=tree.nodeData(swlu33).node_and_node;const oru34=unwrapGrouped(&tree,or34);if (isNonNegLitNode(&tree,oru34)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,oru34))) |orv34| {if (orv34<=255) {lb_id34=z226(&sem,node,ol34);if (lb_id34!=null) or_lit_src34=trimSrc(&tree,oru34);}}}}if (lb_id34) |idn34| {const ids34=tree.getNodeSource(idn34);const byte_s34=if (or_lit_src34) |os34|
try std.fmt.allocPrint(a,"(({s} & 0xff) | {s})",.{ ids34,os34 })
else
try std.fmt.allocPrint(a,"({s} & 0xff)",.{ids34});
const hi_b34=try z86(a,trimSrc(&tree,swru33),lo_cb33 + kv_cb33 - 1);const out_lb34=z247(&tree,sem.parents,ni);const sp_b34=nodeSpan(&tree,@enumFromInt(out_lb34));
const repl_b34=try std.fmt.allocPrint(a,"(({s} >= {s}) and ({s} <= {s}))",.{ byte_s34,trimSrc(&tree,swru33),byte_s34,hi_b34 });
if (repl_b34.len < (sp_b34.end - sp_b34.start)) {try edits.append(a,.{ .start=sp_b34.start,.end=sp_b34.end,.replacement=repl_b34,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}}}if (z283(&tree,&b_cb1,cb_lu33)) |bc_ub1| {
if (std.mem.eql(u8,bc_ub1.name,"@as") and bc_ub1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_ub1.params[0])),"u32")) {
if (z283(&tree,&b_cb2,unwrapGrouped(&tree,bc_ub1.params[1]))) |bc_ub2| {
if (std.mem.eql(u8,bc_ub2.name,"@bitCast") and bc_ub2.params.len==1) {
const id_ub33=unwrapGrouped(&tree,bc_ub2.params[0]);if (z202(&sem,node,id_ub33)) {const id_u33=tree.getNodeSource(id_ub33);const k_src33=trimSrc(&tree,cb_ru33);if (tag==.less_than and kv_cb33>=1 and kv_cb33<=0x8000_0000) {const sp_ub33=nodeSpan(&tree,node);
const repl_ub33=try std.fmt.allocPrint(a,"({s} >= 0 and {s} < {s})",.{ id_u33,id_u33,k_src33 });
try edits.append(a,.{ .start=sp_ub33.start,.end=sp_ub33.end,.replacement=repl_ub33,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;} else if (tag==.greater_than and kv_cb33<=0x7FFF_FFFE) {const sp_ub33=nodeSpan(&tree,node);
const repl_ub33=try std.fmt.allocPrint(a,"({s} < 0 or {s} > {s})",.{ id_u33,id_u33,k_src33 });
try edits.append(a,.{ .start=sp_ub33.start,.end=sp_ub33.end,.replacement=repl_ub33,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}}if (tag==.less_than and tree.nodeTag(cb_lu33)==.bit_and and kv_cb33>=1 and kv_cb33<=0x7FFF_FFFF) {const an_l35,const an_r35=tree.nodeData(cb_lu33).node_and_node;const an_lu35=unwrapGrouped(&tree,an_l35);const an_ru35=unwrapGrouped(&tree,an_r35);if (isNonNegLitNode(&tree,an_ru35)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,an_ru35))) |mv35| {if (mv35<=0xFFFF_FFFF and (mv35 & 0x8000_0000)!=0 and (mv35 & 0x7FFF_FFFF)!=0) {if (z283(&tree,&b_cb1,an_lu35)) |bc_m1| {
if (std.mem.eql(u8,bc_m1.name,"@as") and bc_m1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_m1.params[0])),"u32")) {
if (z283(&tree,&b_cb2,unwrapGrouped(&tree,bc_m1.params[1]))) |bc_m2| {
if (std.mem.eql(u8,bc_m2.name,"@bitCast") and bc_m2.params.len==1) {
const id_m35=unwrapGrouped(&tree,bc_m2.params[0]);if (z202(&sem,node,id_m35)) {const ids_m35=tree.getNodeSource(id_m35);const pmask35:u32=@intCast(mv35 & 0x7FFF_FFFF);const bsrc35=trimSrc(&tree,cb_ru33);const direct_if35=z131(&tree,sem.parents,ni);const sp_m35=nodeSpan(&tree,node);const repl_m35=if (direct_if35)
try std.fmt.allocPrint(a,"({s} >= 0) and (({s} & 0x{x}) < {s})",.{ ids_m35,ids_m35,pmask35,bsrc35 })
else
try std.fmt.allocPrint(a,"(({s} >= 0) and (({s} & 0x{x}) < {s}))",.{ ids_m35,ids_m35,pmask35,bsrc35 });
if (repl_m35.len < (sp_m35.end - sp_m35.start)) {try edits.append(a,.{ .start=sp_m35.start,.end=sp_m35.end,.replacement=repl_m35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}}}}}}}}}if ((tag==.less_or_equal or tag==.less_than) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node) and z125(&tree,sem.parents,ni)) {const r_l35,const r_r35=tree.nodeData(node).node_and_node;const r_lu35=unwrapGrouped(&tree,r_l35);const r_ru35=unwrapGrouped(&tree,r_r35);if (tree.nodeTag(r_lu35)==.sub_wrap and isNonNegLitNode(&tree,r_ru35)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,r_ru35))) |rv35| {const swl35,const swr35=tree.nodeData(r_lu35).node_and_node;const swlu35=unwrapGrouped(&tree,swl35);const swru35=unwrapGrouped(&tree,swr35);if (isNonNegLitNode(&tree,swru35)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,swru35))) |lo35| {var b_s1:[2]Ast.Node.Index=undefined;var b_s2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_s1,swlu35)) |bc_s1| {
if (std.mem.eql(u8,bc_s1.name,"@as") and bc_s1.params.len==2) {
const uty35=sem.canonType(trimSrc(&tree,bc_s1.params[0]));
const is_u64_35=std.mem.eql(u8,uty35,"u64");
const is_u32_35=std.mem.eql(u8,uty35,"u32");
if ((is_u64_35 or (is_u32_35 and tag==.less_or_equal)) and lo35>=1) {const max_sig35:u128=if (is_u64_35) 0x7FFF_FFFF_FFFF_FFFF else 0x7FFF_FFFF;
const sty35=if (is_u64_35) "i64" else "i32";
const range_ok35=if (tag==.less_or_equal)
(lo35<=max_sig35 and rv35<=max_sig35 and (lo35 + rv35)<=max_sig35)
else
(rv35>=1 and rv35<=(max_sig35 + 1) and (lo35 + rv35)<=(max_sig35 + 1));if (range_ok35) {if (z283(&tree,&b_s2,unwrapGrouped(&tree,bc_s1.params[1]))) |bc_s2| {
if (std.mem.eql(u8,bc_s2.name,"@bitCast") and bc_s2.params.len==1) {
const id_s35=unwrapGrouped(&tree,bc_s2.params[0]);if (isSingleNonVolatileSignedIdentV35(&sem,node,id_s35,sty35)) {const hi_val35:u128=if (tag==.less_or_equal) (lo35 + rv35) else (lo35 + rv35 - 1);const hi_s35=try z86(a,trimSrc(&tree,swru35),hi_val35);const ids_s35=tree.getNodeSource(id_s35);const direct_if35=z131(&tree,sem.parents,ni);const sp_s35=nodeSpan(&tree,node);const repl_s35=if (direct_if35)
try std.fmt.allocPrint(a,"({s} >= {s}) and ({s} <= {s})",.{ ids_s35,trimSrc(&tree,swru35),ids_s35,hi_s35 })
else
try std.fmt.allocPrint(a,"(({s} >= {s}) and ({s} <= {s}))",.{ ids_s35,trimSrc(&tree,swru35),ids_s35,hi_s35 });
if (repl_s35.len < (sp_s35.end - sp_s35.start)) {try edits.append(a,.{ .start=sp_s35.start,.end=sp_s35.end,.replacement=repl_s35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}}}}}}}}}if ((tag==.equal_equal or tag==.bang_equal or tag==.less_than or tag==.greater_or_equal) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node) and z125(&tree,sem.parents,ni)) {const iz_l35,const iz_r35=tree.nodeData(node).node_and_node;const iz_lu35=unwrapGrouped(&tree,iz_l35);const iz_ru35=unwrapGrouped(&tree,iz_r35);if (z224(&sem,iz_lu35)) |inner_e35| {if ((tag==.equal_equal or tag==.bang_equal) and isNonNegLitNode(&tree,iz_ru35)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,iz_ru35))) |kv_iz35| {if (kv_iz35<=0x7FFF_FFFF and z174(&sem,node,inner_e35)) {const esrc35=trimSrc(&tree,inner_e35);const rsrc35=trimSrc(&tree,iz_ru35);
const op35=if (tag==.equal_equal) "==" else "!=";
const sp_iz35=nodeSpan(&tree,node);
const repl_iz35=try std.fmt.allocPrint(a,"{s} {s} {s}",.{ esrc35,op35,rsrc35 });
if (repl_iz35.len < (sp_iz35.end - sp_iz35.start)) {try edits.append(a,.{ .start=sp_iz35.start,.end=sp_iz35.end,.replacement=repl_iz35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}} else if ((tag==.equal_equal or tag==.bang_equal) and z174(&sem,node,inner_e35) and z119(&sem,iz_ru35)) {const esrc35=trimSrc(&tree,inner_e35);const rsrc35=trimSrc(&tree,iz_ru35);
const op35=if (tag==.equal_equal) "==" else "!=";
const sp_iz35=nodeSpan(&tree,node);
const repl_iz35=try std.fmt.allocPrint(a,"{s} {s} {s}",.{ esrc35,op35,rsrc35 });
if (repl_iz35.len < (sp_iz35.end - sp_iz35.start)) {try edits.append(a,.{ .start=sp_iz35.start,.end=sp_iz35.end,.replacement=repl_iz35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}} else if ((tag==.less_than or tag==.greater_or_equal) and z202(&sem,node,inner_e35) and (z119(&sem,iz_ru35) or z214(&sem,node,iz_ru35))) {const esrc35=tree.getNodeSource(inner_e35);const rsrc35=trimSrc(&tree,iz_ru35);const direct_if35=z131(&tree,sem.parents,ni);const out_iz35=z247(&tree,sem.parents,ni);const sp_iz35=if (direct_if35) nodeSpan(&tree,node) else nodeSpan(&tree,@enumFromInt(out_iz35));const core_iz35=if (tag==.less_than)
try std.fmt.allocPrint(a,"({s} >= 0) and ({s} < {s})",.{ esrc35,esrc35,rsrc35 })
else
try std.fmt.allocPrint(a,"({s} < 0) or ({s} >= {s})",.{ esrc35,esrc35,rsrc35 });
const repl_iz35=if (direct_if35) core_iz35 else try std.fmt.allocPrint(a,"({s})",.{core_iz35});
if (repl_iz35.len < (sp_iz35.end - sp_iz35.start)) {try edits.append(a,.{ .start=sp_iz35.start,.end=sp_iz35.end,.replacement=repl_iz35,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}} else if (z223(&sem,node,iz_lu35)) |id_iz69| {const ids_iz69=tree.getNodeSource(id_iz69);const rsrc_iz69=trimSrc(&tree,iz_ru35);const rhs_nonneg_lit_ok=if (isNonNegLitNode(&tree,iz_ru35))
((parseNonNegIntOrCharLit(rsrc_iz69) orelse 0x8000_0000)<=0x7FFF_FFFF)
else
false;if ((tag==.equal_equal or tag==.bang_equal) and (rhs_nonneg_lit_ok or z119(&sem,iz_ru35))) {
const op69=if (tag==.equal_equal) "==" else "!=";
const sp_iz69=nodeSpan(&tree,node);
const repl_iz69=try std.fmt.allocPrint(a,"{s} {s} {s}",.{ ids_iz69,op69,rsrc_iz69 });
if (repl_iz69.len < (sp_iz69.end - sp_iz69.start)) {try edits.append(a,.{ .start=sp_iz69.start,.end=sp_iz69.end,.replacement=repl_iz69,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}} else if ((tag==.less_than or tag==.greater_or_equal) and z119(&sem,iz_ru35)) {const direct_if69=z131(&tree,sem.parents,ni);const out_iz69=z247(&tree,sem.parents,ni);const sp_iz69=if (direct_if69) nodeSpan(&tree,node) else nodeSpan(&tree,@enumFromInt(out_iz69));const core_iz69=if (tag==.less_than)
try std.fmt.allocPrint(a,"({s} >= 0) and ({s} < {s})",.{ ids_iz69,ids_iz69,rsrc_iz69 })
else
try std.fmt.allocPrint(a,"({s} < 0) or ({s} >= {s})",.{ ids_iz69,ids_iz69,rsrc_iz69 });
const repl_iz69=if (direct_if69) core_iz69 else try std.fmt.allocPrint(a,"({s})",.{core_iz69});
if (repl_iz69.len < (sp_iz69.end - sp_iz69.start)) {try edits.append(a,.{ .start=sp_iz69.start,.end=sp_iz69.end,.replacement=repl_iz69,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}if ((tag==.less_than or tag==.less_or_equal or tag==.greater_than or tag==.greater_or_equal) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node) and z125(&tree,sem.parents,ni)) {const w_l69,const w_r69=tree.nodeData(node).node_and_node;const w_lu69=unwrapGrouped(&tree,w_l69);const w_ru69=unwrapGrouped(&tree,w_r69);const wtag69=tree.nodeTag(w_lu69);if (((wtag69==.add_wrap and (tag==.less_than or tag==.less_or_equal)) or (wtag69==.sub_wrap and (tag==.greater_than or tag==.greater_or_equal))) and isNonNegLitNode(&tree,w_ru69)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,w_ru69))) |rv69| {const wl69,const wr69=tree.nodeData(w_lu69).node_and_node;const wlu69=unwrapGrouped(&tree,wl69);const wru69=unwrapGrouped(&tree,wr69);if (isNonNegLitNode(&tree,wru69)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,wru69))) |off69| {var b_w1:[2]Ast.Node.Index=undefined;var b_w2:[2]Ast.Node.Index=undefined;
if (z283(&tree,&b_w1,wlu69)) |bc_w1| {
if (std.mem.eql(u8,bc_w1.name,"@as") and bc_w1.params.len==2) {
const uty69=sem.canonType(trimSrc(&tree,bc_w1.params[0]));
const is_u64_69=std.mem.eql(u8,uty69,"u64");
const is_u32_69=std.mem.eql(u8,uty69,"u32");
if ((is_u64_69 or is_u32_69) and off69>=1) {const max_sig69:u128=if (is_u64_69) 0x7FFF_FFFF_FFFF_FFFF else 0x7FFF_FFFF;
const sty69=if (is_u64_69) "i64" else "i32";
if (off69<=max_sig69) {if (z283(&tree,&b_w2,unwrapGrouped(&tree,bc_w1.params[1]))) |bc_w2| {
if (std.mem.eql(u8,bc_w2.name,"@bitCast") and bc_w2.params.len==1) {
const raw_w69=bc_w2.params[0];const inner_w69=unwrapGrouped(&tree,raw_w69);if (z175(&sem,node,inner_w69,sty69)) {const esrc69=if (tree.nodeTag(raw_w69)==.grouped_expression)
try z88(a,&tree,inner_w69)
else
trimSrc(&tree,inner_w69);const direct_if69=z131(&tree,sem.parents,ni);const sp_w69=nodeSpan(&tree,node);if (wtag69==.add_wrap) {const add_ok69=if (tag==.less_than)
(rv69>=1 and rv69<=(max_sig69 + 1) and (rv69 - 1)<=(max_sig69 + off69))
else
(rv69<=max_sig69);if (add_ok69) {const eff_max69:i128=if (tag==.less_than) @as(i128,@intCast(rv69 - 1)) else @as(i128,@intCast(rv69));const hi_signed69:i128=eff_max69 - @as(i128,@intCast(off69));if (hi_signed69<=@as(i128,@intCast(max_sig69))) {
const core_add69=try std.fmt.allocPrint(a,"({s} >= -{d}) and ({s} <= {d})",.{ esrc69,off69,esrc69,hi_signed69 });
const repl_add69=if (direct_if69) core_add69 else try std.fmt.allocPrint(a,"({s})",.{core_add69});
if (repl_add69.len < (sp_w69.end - sp_w69.start)) {try edits.append(a,.{ .start=sp_w69.start,.end=sp_w69.end,.replacement=repl_add69,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}} else {const sub_ok69=if (tag==.greater_than)
(rv69<=max_sig69 and (off69 + rv69)<=max_sig69)
else
(rv69>=1 and rv69<=(max_sig69 + 1) and (off69 + rv69 - 1)<=max_sig69);if (sub_ok69) {const hi_u69:u128=if (tag==.greater_than) (off69 + rv69) else (off69 + rv69 - 1);const hi_s69=try z86(a,trimSrc(&tree,wru69),hi_u69);
const core_sub69=try std.fmt.allocPrint(a,"({s} < {s}) or ({s} > {s})",.{ esrc69,trimSrc(&tree,wru69),esrc69,hi_s69 });
const repl_sub69=if (direct_if69) core_sub69 else try std.fmt.allocPrint(a,"({s})",.{core_sub69});
if (repl_sub69.len < (sp_w69.end - sp_w69.start)) {try edits.append(a,.{ .start=sp_w69.start,.end=sp_w69.end,.replacement=repl_sub69,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}}}}}}}}}}}if (tag==.less_than and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const lt_l32,const lt_r32=tree.nodeData(node).node_and_node;const lt_lu32=unwrapGrouped(&tree,lt_l32);const lt_ru32=unwrapGrouped(&tree,lt_r32);if (isNonNegLitNode(&tree,lt_ru32)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lt_ru32))) |bnd32| {if (bnd32>=1 and bnd32<=256) {var b_lt1:[2]Ast.Node.Index=undefined;var b_lt2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_lt1,lt_lu32)) |bc_lt1| {
if (std.mem.eql(u8,bc_lt1.name,"@as") and bc_lt1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_lt1.params[0])),"u32")) {
if (z283(&tree,&b_lt2,unwrapGrouped(&tree,bc_lt1.params[1]))) |bc_lt2| {
if (std.mem.eql(u8,bc_lt2.name,"@bitCast") and bc_lt2.params.len==1) {
const sub_lt32=unwrapGrouped(&tree,bc_lt2.params[0]);if (tree.nodeTag(sub_lt32)==.sub) {const sl32,const sr32=tree.nodeData(sub_lt32).node_and_node;const slu32=unwrapGrouped(&tree,sl32);const sru32=unwrapGrouped(&tree,sr32);if (isNonNegLitNode(&tree,sru32)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sru32))) |lo32| {if (lo32<=255 and (lo32 + bnd32)<=256) {var b_lt3:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_lt3,slu32)) |bc_lt3| {
if (std.mem.eql(u8,bc_lt3.name,"@as") and bc_lt3.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_lt3.params[0])),"i32")) {
if (z176(&sem,bc_lt3.params[1])) {const u8_s32=try safeExprStr(a,&tree,unwrapGrouped(&tree,bc_lt3.params[1]));const hi_s32=try z87(a,trimSrc(&tree,sru32),lo32 + bnd32 - 1);const sp_lt32=nodeSpan(&tree,node);
const repl_lt32=try std.fmt.allocPrint(a,"(({s} >= {s}) and ({s} <= {s}))",.{ u8_s32,trimSrc(&tree,sru32),u8_s32,hi_s32 });
try edits.append(a,.{ .start=sp_lt32.start,.end=sp_lt32.end,.replacement=repl_lt32,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}}}}}}}if (tree.nodeTag(lt_lu32)==.sub_wrap) {const sw_l32,const sw_r32=tree.nodeData(lt_lu32).node_and_node;const sw_lu32=unwrapGrouped(&tree,sw_l32);const sw_ru32=unwrapGrouped(&tree,sw_r32);if (isNonNegLitNode(&tree,sw_ru32)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sw_ru32))) |lo_sw32| {if (lo_sw32<=255 and (lo_sw32 + bnd32)<=256) {if (z283(&tree,&b_lt1,sw_lu32)) |bc_sw1| {
if (std.mem.eql(u8,bc_sw1.name,"@as") and bc_sw1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_sw1.params[0])),"u32")) {
if (z283(&tree,&b_lt2,unwrapGrouped(&tree,bc_sw1.params[1]))) |bc_sw2| {
if (std.mem.eql(u8,bc_sw2.name,"@bitCast") and bc_sw2.params.len==1) {
const cid32=unwrapGrouped(&tree,bc_sw2.params[0]);if (z128(&sem,node,cid32)) {const id_s32=tree.getNodeSource(cid32);const hi_sw32=try z87(a,trimSrc(&tree,sw_ru32),lo_sw32 + bnd32 - 1);const sp_sw32=nodeSpan(&tree,node);
const repl_sw32=try std.fmt.allocPrint(a,"(({s} >= {s}) and ({s} <= {s}))",.{ id_s32,trimSrc(&tree,sw_ru32),id_s32,hi_sw32 });
try edits.append(a,.{ .start=sp_sw32.start,.end=sp_sw32.end,.replacement=repl_sw32,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;n_narrow_cmp += 1;continue;}}}}}}}}}}}}}if ((tag==.shr or tag==.div) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const nw_l32,const nw_r32=tree.nodeData(node).node_and_node;const nw_lu32=unwrapGrouped(&tree,nw_l32);const nw_ru32=unwrapGrouped(&tree,nw_r32);if (tree.nodeTag(nw_lu32)==.negation_wrap and isNonNegLitNode(&tree,nw_ru32)) {const neg_sub32=unwrapGrouped(&tree,tree.nodeData(nw_lu32).node);var b_nw32:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_nw32,neg_sub32)) |bc_nw32| {
if (std.mem.eql(u8,bc_nw32.name,"@as") and bc_nw32.params.len==2) {
const fty32=sem.canonType(trimSrc(&tree,bc_nw32.params[0]));
if (std.mem.eql(u8,fty32,"u32") or std.mem.eql(u8,fty32,"u64")) {
const lit_nw_n=unwrapGrouped(&tree,bc_nw32.params[1]);if (isNonNegLitNode(&tree,lit_nw_n)) {
const w_nw:u7=if (std.mem.eql(u8,fty32,"u32")) 32 else 64;
const max_nw:u128=if (w_nw==32) 0xFFFF_FFFF else 0xFFFF_FFFF_FFFF_FFFF;const lv_nw=parseNonNegIntOrCharLit(trimSrc(&tree,lit_nw_n)) orelse 0;const kv_nw=parseNonNegIntOrCharLit(trimSrc(&tree,nw_ru32)) orelse 0;const k_ok32=if (tag==.shr) (kv_nw>=1 and kv_nw < w_nw) else (kv_nw>=2 and kv_nw<=max_nw);if (lv_nw>=1 and lv_nw<=max_nw and k_ok32) {const out_nw=z247(&tree,sem.parents,ni);const p_nw=sem.parents[out_nw];var anc_ok32=false;if (p_nw!=0) {const pm_n32:Ast.Node.Index=@enumFromInt(p_nw);const pm_tag32=tree.nodeTag(pm_n32);if (pm_tag32==.bit_and or pm_tag32==.bit_or or pm_tag32==.bit_xor) {const pl32,const pr32=tree.nodeData(pm_n32).node_and_node;const peer_nw=unwrapGrouped(&tree,if (@intFromEnum(pl32)==out_nw) pr32 else pl32);if (!isAsBuiltinCallNode(&tree,peer_nw) and !isDestInferredCastBuiltin(&tree,peer_nw) and !z42(&tree,peer_nw)) {if (exactStaticType(&sem,peer_nw,0)) |pty_nw| {anc_ok32=std.mem.eql(u8,pty_nw,fty32);}}} else if (pm_tag32==.assign_bit_and or pm_tag32==.assign_bit_or or pm_tag32==.assign_bit_xor) {const pl32,const pr32=tree.nodeData(pm_n32).node_and_node;if (@intFromEnum(pr32)==out_nw) {if (exactStaticType(&sem,unwrapGrouped(&tree,pl32),0)) |lty_nw| {
anc_ok32=std.mem.eql(u8,lty_nw,fty32);}}}}if (anc_ok32) {const neg_u64:u64=if (w_nw==32) @as(u64,0 -% @as(u32,@intCast(lv_nw))) else (0 -% @as(u64,@intCast(lv_nw)));const fold_u64:u64=if (tag==.shr) (neg_u64 >> @intCast(kv_nw)) else (neg_u64 / @as(u64,@intCast(kv_nw)));const sp_nw=nodeSpan(&tree,@enumFromInt(out_nw));
const repl_nw=try std.fmt.allocPrint(a,"0x{x}",.{fold_u64});
try edits.append(a,.{ .start=sp_nw.start,.end=sp_nw.end,.replacement=repl_nw,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[ni]=true;peeled_nodes[@intFromEnum(neg_sub32)]=true;n_peer_lit += 1;continue;}}}}}}}}if (tag==.mul and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const zm_l32,const zm_r32=tree.nodeData(node).node_and_node;const zm_lu32=unwrapGrouped(&tree,zm_l32);const zm_ru32=unwrapGrouped(&tree,zm_r32);const lhs_z=isNonNegLitNode(&tree,zm_lu32) and (parseNonNegIntOrCharLit(trimSrc(&tree,zm_lu32)) orelse 1)==0;const rhs_z=isNonNegLitNode(&tree,zm_ru32) and (parseNonNegIntOrCharLit(trimSrc(&tree,zm_ru32)) orelse 1)==0;if (lhs_z!=rhs_z) {const as_cand32=if (lhs_z) zm_r32 else zm_l32;if (z113(&sem,as_cand32)) |nv_zm| {
if ((std.mem.eql(u8,nv_zm.wide_ty,"i32") or std.mem.eql(u8,nv_zm.wide_ty,"u32") or std.mem.eql(u8,nv_zm.wide_ty,"i64") or std.mem.eql(u8,nv_zm.wide_ty,"u64")) and
z173(&sem,nv_zm.inner_node) and !z42(&tree,nv_zm.inner_node)){const out_zm=z247(&tree,sem.parents,ni);const p_zm=sem.parents[out_zm];if (p_zm!=0) {const pa_zm:Ast.Node.Index=@enumFromInt(p_zm);const pa_tag32=tree.nodeTag(pa_zm);if (pa_tag32==.add or pa_tag32==.sub or pa_tag32==.add_wrap or pa_tag32==.sub_wrap) {const al_zm,const ar_zm=tree.nodeData(pa_zm).node_and_node;const peer_zm=unwrapGrouped(&tree,if (@intFromEnum(al_zm)==out_zm) ar_zm else al_zm);var zm_anc_ok33=false;if (!peeled_nodes[@intFromEnum(peer_zm)] and !z218(&tree,peer_zm) and !isAsBuiltinCallNode(&tree,peer_zm) and !isDestInferredCastBuiltin(&tree,peer_zm) and !z42(&tree,peer_zm)) {if (exactStaticType(&sem,peer_zm,0)) |pty_zm| {if (std.mem.eql(u8,pty_zm,nv_zm.wide_ty)) zm_anc_ok33=true;}}if (!zm_anc_ok33 and z92(&sem,peeled_nodes,p_zm,peer_zm,nv_zm.wide_ty)) {zm_anc_ok33=true;}if (zm_anc_ok33) {const sp_zm=nodeSpan(&tree,nv_zm.as_node);try edits.append(a,.{ .start=sp_zm.start,.end=sp_zm.end,.replacement=try safeExprStr(a,&tree,nv_zm.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nv_zm.as_node)]=true;peeled_nodes[ni]=true;n_peer_lit += 1;continue;}}}}}}}
if (tag==.equal_equal or tag==.bang_equal or tag==.less_than or tag==.less_or_equal or tag==.greater_than or tag==.greater_or_equal) {const lhs,const rhs=tree.nodeData(node).node_and_node;const nl_opt=z113(&sem,lhs);const nr_opt=z113(&sem,rhs);if (nl_opt!=null and nr_opt!=null) {const nl=nl_opt.?;const nr=nr_opt.?;if (std.mem.eql(u8,nl.wide_ty,nr.wide_ty) and std.mem.eql(u8,nl.narrow_ty,nr.narrow_ty)) {const sp_l=nodeSpan(&tree,nl.as_node);const sp_r=nodeSpan(&tree,nr.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;peeled_nodes[@intFromEnum(nr.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==", .bang_equal => "!=", .less_than => "<", .less_or_equal => "<=", .greater_than => ">", .greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{
.doc_idx=led.cur_doc_idx, .file=led.cur_file, .operator=op_sym, .ast_tag=@tagName(tag), .wide_type=try led.alloc.dupe(u8,nl.wide_ty), .narrow_unsigned_type=try led.alloc.dupe(u8,nl.narrow_ty), .shape="both_narrow_expr", });}
n_narrow_cmp += 2;continue;}}if (nl_opt) |nl| {const ru_bare=unwrapGrouped(&tree,rhs);if (isNonNegLitNode(&tree,ru_bare)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru_bare))) |lv| {if (maxValueOfNarrowInt(nl.narrow_ty)) |mv| {if (lv<=mv) {const sp_l=nodeSpan(&tree,nl.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==",.bang_equal => "!=",.less_than => "<", .less_or_equal => "<=",.greater_than => ">",.greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{
.doc_idx=led.cur_doc_idx, .file=led.cur_file, .operator=op_sym, .ast_tag=@tagName(tag), .wide_type=try led.alloc.dupe(u8,nl.wide_ty), .narrow_unsigned_type=try led.alloc.dupe(u8,nl.narrow_ty), .shape="lhs_narrow_rhs_bare_lit", });}
n_narrow_cmp += 1;continue;}}}}if (isAsNonNegLit(&sem,rhs)) |rl| {if (std.mem.eql(u8,nl.wide_ty,rl.ty)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,rl.lit_node))) |lv| {if (maxValueOfNarrowInt(nl.narrow_ty)) |mv| {if (lv<=mv) {const sp_l=nodeSpan(&tree,nl.as_node);const sp_r=nodeSpan(&tree,rl.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=trimSrc(&tree,rl.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;peeled_nodes[@intFromEnum(rl.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==", .bang_equal => "!=", .less_than => "<", .less_or_equal => "<=", .greater_than => ">", .greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{
.doc_idx=led.cur_doc_idx, .file=led.cur_file, .operator=op_sym, .ast_tag=@tagName(tag), .wide_type=try led.alloc.dupe(u8,nl.wide_ty), .narrow_unsigned_type=try led.alloc.dupe(u8,nl.narrow_ty), .shape="lhs_narrow_rhs_lit", });}
n_narrow_cmp += 2;continue;}}}}}}if (nr_opt) |nr| {const lu_bare=unwrapGrouped(&tree,lhs);if (isNonNegLitNode(&tree,lu_bare)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lu_bare))) |lv| {if (maxValueOfNarrowInt(nr.narrow_ty)) |mv| {if (lv<=mv) {const sp_r=nodeSpan(&tree,nr.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==",.bang_equal => "!=",.less_than => "<", .less_or_equal => "<=",.greater_than => ">",.greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{
.doc_idx=led.cur_doc_idx, .file=led.cur_file, .operator=op_sym, .ast_tag=@tagName(tag), .wide_type=try led.alloc.dupe(u8,nr.wide_ty), .narrow_unsigned_type=try led.alloc.dupe(u8,nr.narrow_ty), .shape="lhs_bare_lit_rhs_narrow", });}
n_narrow_cmp += 1;continue;}}}}if (isAsNonNegLit(&sem,lhs)) |ll| {if (std.mem.eql(u8,nr.wide_ty,ll.ty)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ll.lit_node))) |lv| {if (maxValueOfNarrowInt(nr.narrow_ty)) |mv| {if (lv<=mv) {const sp_l=nodeSpan(&tree,ll.as_node);const sp_r=nodeSpan(&tree,nr.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=trimSrc(&tree,ll.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ll.as_node)]=true;peeled_nodes[@intFromEnum(nr.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==", .bang_equal => "!=", .less_than => "<", .less_or_equal => "<=", .greater_than => ">", .greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{
.doc_idx=led.cur_doc_idx, .file=led.cur_file, .operator=op_sym, .ast_tag=@tagName(tag), .wide_type=try led.alloc.dupe(u8,nr.wide_ty), .narrow_unsigned_type=try led.alloc.dupe(u8,nr.narrow_ty), .shape="lhs_lit_rhs_narrow", });}
n_narrow_cmp += 2;continue;}}}}}}if (!peeled_nodes[@intFromEnum(unwrapGrouped(&tree,lhs))] and !peeled_nodes[@intFromEnum(unwrapGrouped(&tree,rhs))]) {const lu_c=unwrapGrouped(&tree,lhs);const ru_c=unwrapGrouped(&tree,rhs);const ltag=tree.nodeTag(lu_c);if (ltag==.bit_and or ltag==.bit_or or ltag==.bit_xor or ltag==.shl or ltag==.shr) {
const cand_tys=[_][]const u8{ "u8","u16" };
for (cand_tys) |cty| {if (try tryLowerExprToNarrowUnsigned(a,&sem,lu_c,cty,0)) |nl_res| {if (nl_res.has_runtime_type and !nl_res.may_have_high_bits_in_wide and nl_res.casts_saved>=1) {const mv=maxValueOfNarrowInt(cty).?;if (isNonNegLitNode(&tree,ru_c)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru_c))) |lv| {if (lv<=mv) {const sp_l=nodeSpan(&tree,lhs);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=nl_res.code,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(lu_c)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==",.bang_equal => "!=",.less_than => "<", .less_or_equal => "<=",.greater_than => ">",.greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.operator=op_sym,.ast_tag=@tagName(tag),.wide_type="i32_or_u32",.narrow_unsigned_type=cty,.shape="lhs_masked_narrow_rhs_bare_lit" });}
n_narrow_cmp += nl_res.casts_saved;break;}}} else if (isAsNonNegLit(&sem,rhs)) |rl| {if (parseNonNegIntOrCharLit(trimSrc(&tree,rl.lit_node))) |lv| {if (lv<=mv) {const sp_l=nodeSpan(&tree,lhs);const sp_r=nodeSpan(&tree,rl.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=nl_res.code,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=trimSrc(&tree,rl.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(lu_c)]=true;peeled_nodes[@intFromEnum(rl.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==",.bang_equal => "!=",.less_than => "<", .less_or_equal => "<=",.greater_than => ">",.greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.operator=op_sym,.ast_tag=@tagName(tag),.wide_type=try led.alloc.dupe(u8,rl.ty),.narrow_unsigned_type=cty,.shape="lhs_masked_narrow_rhs_lit" });}
n_narrow_cmp += nl_res.casts_saved + 1;break;}}} else if (z113(&sem,rhs)) |nr2| {if (std.mem.eql(u8,nr2.narrow_ty,cty)) {const sp_l=nodeSpan(&tree,lhs);const sp_r=nodeSpan(&tree,nr2.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=nl_res.code,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr2.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(lu_c)]=true;peeled_nodes[@intFromEnum(nr2.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==",.bang_equal => "!=",.less_than => "<", .less_or_equal => "<=",.greater_than => ">",.greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.operator=op_sym,.ast_tag=@tagName(tag),.wide_type=try led.alloc.dupe(u8,nr2.wide_ty),.narrow_unsigned_type=cty,.shape="lhs_masked_narrow_rhs_narrow" });}
n_narrow_cmp += nl_res.casts_saved + 1;break;}}}}}}}if (nl_opt) |nl| {
if (nl.narrow_ty.len>=2 and nl.narrow_ty[0]=='i' and !peeled_nodes[@intFromEnum(nl.as_node)]) {
if (z162(&sem,rhs)) |rneg| {if (std.mem.eql(u8,nl.wide_ty,rneg.ty)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,rneg.lit_node))) |lv| {if (maxValueOfNarrowInt(nl.narrow_ty)) |mv| {if (lv<=mv) {const sp_l=nodeSpan(&tree,nl.as_node);const sp_r=nodeSpan(&tree,rneg.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=trimSrc(&tree,rneg.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;peeled_nodes[@intFromEnum(rneg.as_node)]=true;n_narrow_cmp += 2;continue;}}}}}}}if (nl_opt) |nl| {const ru_p=unwrapGrouped(&tree,rhs);if ((isAnyIntType(nl.narrow_ty) or isFloatType(nl.narrow_ty)) and !peeled_nodes[@intFromEnum(nl.as_node)] and !peeled_nodes[@intFromEnum(ru_p)] and !isAsBuiltinCallNode(&tree,ru_p) and !z42(&tree,ru_p) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (exactStaticType(&sem,ru_p,0)) |rty| {if (std.mem.eql(u8,rty,nl.wide_ty)) {const sp_l=nodeSpan(&tree,nl.as_node);
try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==",.bang_equal => "!=",.less_than => "<", .less_or_equal => "<=",.greater_than => ">",.greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.operator=op_sym,.ast_tag=@tagName(tag),.wide_type=try led.alloc.dupe(u8,nl.wide_ty),.narrow_unsigned_type=try led.alloc.dupe(u8,nl.narrow_ty),.shape="lhs_narrow_rhs_wide_peer" });}
n_narrow_cmp += 1;continue;}}}}if (nr_opt) |nr| {const lu_p=unwrapGrouped(&tree,lhs);if ((isAnyIntType(nr.narrow_ty) or isFloatType(nr.narrow_ty)) and !peeled_nodes[@intFromEnum(nr.as_node)] and !peeled_nodes[@intFromEnum(lu_p)] and !isAsBuiltinCallNode(&tree,lu_p) and !z42(&tree,lu_p) and !hasAnyEditInsideNode(&tree,edits.items,lhs)) {if (exactStaticType(&sem,lu_p,0)) |lty| {if (std.mem.eql(u8,lty,nr.wide_ty)) {const sp_r=nodeSpan(&tree,nr.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr.as_node)]=true;if (g_site_ledger) |led| {const op_sym:[]const u8=switch (tag) {
.equal_equal => "==",.bang_equal => "!=",.less_than => "<", .less_or_equal => "<=",.greater_than => ">",.greater_or_equal => ">=", else => "?",};
try local_fa6b.append(a,.{ .doc_idx=led.cur_doc_idx,.file=led.cur_file,.operator=op_sym,.ast_tag=@tagName(tag),.wide_type=try led.alloc.dupe(u8,nr.wide_ty),.narrow_unsigned_type=try led.alloc.dupe(u8,nr.narrow_ty),.shape="lhs_wide_peer_rhs_narrow" });}
n_narrow_cmp += 1;continue;}}}
}            // FA51b-cmp (v2.0_rev2) & FA53a-cmp (v2.1):`NarrowU_Peer cmp @as(TruncU,@truncate(BoundedWideExpr))` -> `NarrowU_Peer cmp BoundedWideExpr` and `FA52c-cmp`:`NarrowU_Peer cmp ((@as(WideU,NarrowU_X) >>/& ...))`
if (!peeled_nodes[@intFromEnum(unwrapGrouped(&tree,lhs))] and !peeled_nodes[@intFromEnum(unwrapGrouped(&tree,rhs))] and !hasAnyEditInsideNode(&tree,edits.items,node)) {const lu_c=unwrapGrouped(&tree,lhs);const ru_c=unwrapGrouped(&tree,rhs);if (exactStaticType(&sem,lu_c,0)) |lty_c| {if (isUnsignedIntAtLeast2(lty_c)) {if (isDirectAsTruncateToType(&sem,ru_c,lty_c)) |at_r| {const max_c=maxValueOfNarrowInt(lty_c) orelse 0;if (isStrictValueSubtype(lty_c,at_r.wide_ty) and (z124(&sem,at_r.x_inner,lty_c) or z215(&sem,at_r.x_inner,max_c))) {const sp_r=nodeSpan(&tree,at_r.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,at_r.x_inner),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(at_r.as_node)]=true;peeled_nodes[@intFromEnum(lu_c)]=true;n_narrow_cmp += 1;continue;}}const rtag_c=tree.nodeTag(ru_c);
if ((rtag_c==.bit_and or rtag_c==.bit_or or rtag_c==.bit_xor or rtag_c==.shl or rtag_c==.shr) and (std.mem.eql(u8,lty_c,"u8") or std.mem.eql(u8,lty_c,"u16")) and !isAsBuiltinCallNode(&tree,lu_c)) {
if (try tryLowerExprToNarrowUnsigned(a,&sem,ru_c,lty_c,0)) |nr_m| {if (nr_m.has_runtime_type and !nr_m.may_have_high_bits_in_wide and !nr_m.had_wide_overflow and nr_m.casts_saved>=1) {const sp_r=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=nr_m.code,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ru_c)]=true;peeled_nodes[@intFromEnum(lu_c)]=true;n_narrow_cmp += nr_m.casts_saved;continue;}}}}}if (exactStaticType(&sem,ru_c,0)) |rty_c| {if (isUnsignedIntAtLeast2(rty_c)) {var b_atl:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_atl,lu_c)) |bc_atl| {
if (std.mem.eql(u8,bc_atl.name,"@as") and bc_atl.params.len==2) {
const tr_ty_l=sem.canonType(trimSrc(&tree,bc_atl.params[0]));if (isUnsignedIntAtLeast2(tr_ty_l) and (std.mem.eql(u8,rty_c,tr_ty_l) or isStrictValueSubtype(rty_c,tr_ty_l))) {if (isDirectAsTruncateToType(&sem,lu_c,tr_ty_l)) |at_l| {const max_c=maxValueOfNarrowInt(tr_ty_l) orelse 0;if (isStrictValueSubtype(rty_c,at_l.wide_ty) and (z124(&sem,at_l.x_inner,tr_ty_l) or z215(&sem,at_l.x_inner,max_c))) {const sp_l=nodeSpan(&tree,at_l.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,at_l.x_inner),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(at_l.as_node)]=true;peeled_nodes[@intFromEnum(ru_c)]=true;n_narrow_cmp += 1;continue;}}}}}}}}}if ((tag==.equal_equal or tag==.bang_equal) and !isInsideTypeOf(&tree,sem.parents,ni) and
!hasAnyEditInsideNode(&tree,edits.items,node)){const cl_eq,const cr_eq=tree.nodeData(node).node_and_node;const clu_eq=unwrapGrouped(&tree,cl_eq);const cru_eq=unwrapGrouped(&tree,cr_eq);const sub_side_opt:?struct { as_n:Ast.Node.Index,lit_n:Ast.Node.Index }=if (isNonNegLitNode(&tree,cru_eq))
.{ .as_n=clu_eq,.lit_n=cru_eq }else if (isNonNegLitNode(&tree,clu_eq))
.{ .as_n=cru_eq,.lit_n=clu_eq }else
null;if (sub_side_opt) |ss| {if (!peeled_nodes[@intFromEnum(ss.as_n)]) {var b_seq:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_seq,ss.as_n)) |bc_seq| {
if (std.mem.eql(u8,bc_seq.name,"@as") and bc_seq.params.len==2) {
const sub_u_eq=sem.canonType(trimSrc(&tree,bc_seq.params[0]));if (z249(sub_u_eq)) |w_sub_eq| {if (w_sub_eq>=1 and w_sub_eq<=31 and w_sub_eq!=8 and w_sub_eq!=16) {const tr_eq=unwrapGrouped(&tree,bc_seq.params[1]);var b_treq:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_treq,tr_eq)) |bc_treq| {
if (std.mem.eql(u8,bc_treq.name,"@truncate") and bc_treq.params.len==1) {
const x_eq=unwrapGrouped(&tree,bc_treq.params[0]);if (!z42(&tree,x_eq) and !isAsBuiltinCallNode(&tree,x_eq) and !isDestInferredCastBuiltin(&tree,x_eq)) {if (exactStaticType(&sem,x_eq,0)) |src_ueq| {if (z249(src_ueq)) |w_src_eq| {if (w_src_eq>=2 and w_sub_eq < w_src_eq) {const mask_eq:u64=(@as(u64,1) << @intCast(w_sub_eq)) - 1;if (parseNonNegIntOrCharLit(trimSrc(&tree,ss.lit_n))) |lv_eq| {if (lv_eq<=mask_eq) {const sp_eq=nodeSpan(&tree,ss.as_n);const xs_eq=try safeExprStr(a,&tree,x_eq);
const repl_eq=try std.fmt.allocPrint(a,"({s} & 0x{x})",.{ xs_eq,mask_eq });
try edits.append(a,.{ .start=sp_eq.start,.end=sp_eq.end,.replacement=repl_eq,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ss.as_n)]=true;n_narrow_cmp += 1;continue;}}}}}}}}}}}}}}}if (isComparisonTagV29(tag) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const cl_p,const cr_p=tree.nodeData(node).node_and_node;const clu_p=unwrapGrouped(&tree,cl_p);const cru_p=unwrapGrouped(&tree,cr_p);const arms_p=[2]struct { as_n:Ast.Node.Index,peer_n:Ast.Node.Index }{.{ .as_n=clu_p,.peer_n=cru_p },.{ .as_n=cru_p,.peer_n=clu_p },};var peeled_sub_cmp=false;for (arms_p) |arm_p| {if (peeled_nodes[@intFromEnum(arm_p.as_n)] or peeled_nodes[@intFromEnum(arm_p.peer_n)]) continue;if (isNonNegLitNode(&tree,arm_p.peer_n) or isAsBuiltinCallNode(&tree,arm_p.peer_n) or isDestInferredCastBuiltin(&tree,arm_p.peer_n) or z42(&tree,arm_p.peer_n)) continue;var b_sp:[2]Ast.Node.Index=undefined;const bc_sp=z283(&tree,&b_sp,arm_p.as_n) orelse continue;
if (!std.mem.eql(u8,bc_sp.name,"@as") or bc_sp.params.len!=2) continue;
const sub_u_p=sem.canonType(trimSrc(&tree,bc_sp.params[0]));const w_sub_p=z249(sub_u_p) orelse continue;if (w_sub_p < 1 or w_sub_p > 31 or w_sub_p==8 or w_sub_p==16) continue;const peer_ty_p=exactStaticType(&sem,arm_p.peer_n,0) orelse continue;if (!std.mem.eql(u8,peer_ty_p,sub_u_p)) continue;const tr_p=unwrapGrouped(&tree,bc_sp.params[1]);var b_trp:[2]Ast.Node.Index=undefined;const bc_trp=z283(&tree,&b_trp,tr_p) orelse continue;
if (!std.mem.eql(u8,bc_trp.name,"@truncate") or bc_trp.params.len!=1) continue;
const x_p=unwrapGrouped(&tree,bc_trp.params[0]);if (z42(&tree,x_p) or isAsBuiltinCallNode(&tree,x_p) or isDestInferredCastBuiltin(&tree,x_p)) continue;const src_u_p=exactStaticType(&sem,x_p,0) orelse continue;const w_src_p=z249(src_u_p) orelse continue;if (w_src_p>=2 and w_sub_p < w_src_p) {const mask_p:u64=(@as(u64,1) << @intCast(w_sub_p)) - 1;const sp_p=nodeSpan(&tree,arm_p.as_n);const xs_p=try safeExprStr(a,&tree,x_p);
const repl_p=try std.fmt.allocPrint(a,"({s} & 0x{x})",.{ xs_p,mask_p });
try edits.append(a,.{ .start=sp_p.start,.end=sp_p.end,.replacement=repl_p,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(arm_p.as_n)]=true;peeled_nodes[@intFromEnum(arm_p.peer_n)]=true;n_narrow_cmp += 1;peeled_sub_cmp=true;break;}}if (peeled_sub_cmp) continue;}if (isComparisonTagV29(tag) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const cl_ic,const cr_ic=tree.nodeData(node).node_and_node;const clu_ic=unwrapGrouped(&tree,cl_ic);const cru_ic=unwrapGrouped(&tree,cr_ic);const arms_ic=[2]struct { cast_n:Ast.Node.Index,peer_n:Ast.Node.Index }{.{ .cast_n=clu_ic,.peer_n=cru_ic },.{ .cast_n=cru_ic,.peer_n=clu_ic },};var peeled_ic_cmp=false;for (arms_ic) |arm_ic| {if (peeled_nodes[@intFromEnum(arm_ic.cast_n)] or peeled_nodes[@intFromEnum(arm_ic.peer_n)]) continue;if (isAsBuiltinCallNode(&tree,arm_ic.peer_n) or isDestInferredCastBuiltin(&tree,arm_ic.peer_n) or z42(&tree,arm_ic.peer_n)) continue;var b_asic:[2]Ast.Node.Index=undefined;const bc_asic=z283(&tree,&b_asic,arm_ic.cast_n) orelse continue;
if (!std.mem.eql(u8,bc_asic.name,"@as") or bc_asic.params.len!=2) continue;
const sub_u_ic=sem.canonType(trimSrc(&tree,bc_asic.params[0]));
if (!std.mem.eql(u8,sub_u_ic,"u8") and !std.mem.eql(u8,sub_u_ic,"u16") and !std.mem.eql(u8,sub_u_ic,"u32")) continue;
const in_ic=unwrapGrouped(&tree,bc_asic.params[1]);var b_ic2:[2]Ast.Node.Index=undefined;const bc_ic2=z283(&tree,&b_ic2,in_ic) orelse continue;
if (!std.mem.eql(u8,bc_ic2.name,"@intCast") or bc_ic2.params.len!=1) continue;
const x_ic=unwrapGrouped(&tree,bc_ic2.params[0]);if (tree.nodeTag(x_ic)!=.identifier or z42(&tree,x_ic)) continue;const src_ty_ic=exactStaticType(&sem,x_ic,0) orelse continue;const peer_ty_ic=exactStaticType(&sem,arm_ic.peer_n,0) orelse continue;if (!std.mem.eql(u8,peer_ty_ic,sub_u_ic)) continue;
if (!isAnyIntType(src_ty_ic) or std.mem.eql(u8,src_ty_ic,"usize") or std.mem.eql(u8,src_ty_ic,"isize")) continue;
if (!isStrictValueSubtype(sub_u_ic,src_ty_ic)) continue;if (z145(&sem,node,x_ic,src_ty_ic,sub_u_ic)) {const sp_ic=nodeSpan(&tree,arm_ic.cast_n);try edits.append(a,.{ .start=sp_ic.start,.end=sp_ic.end,.replacement=try safeExprStr(a,&tree,x_ic),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(arm_ic.cast_n)]=true;peeled_nodes[@intFromEnum(arm_ic.peer_n)]=true;n_narrow_cmp += 1;peeled_ic_cmp=true;break;}}if (peeled_ic_cmp) continue;}if (isComparisonTagV29(tag) and !isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const dl_69,const dr_69=tree.nodeData(node).node_and_node;const dlu_69=unwrapGrouped(&tree,dl_69);const dru_69=unwrapGrouped(&tree,dr_69);const darms_69=[2]struct { cast_n:Ast.Node.Index,peer_n:Ast.Node.Index }{.{ .cast_n=dlu_69,.peer_n=dru_69 },.{ .cast_n=dru_69,.peer_n=dlu_69 },};var peeled_dom_69=false;for (darms_69) |da| {if (peeled_nodes[@intFromEnum(da.cast_n)] or peeled_nodes[@intFromEnum(da.peer_n)]) continue;if (isAsBuiltinCallNode(&tree,da.peer_n) or isDestInferredCastBuiltin(&tree,da.peer_n) or z42(&tree,da.peer_n)) continue;var b_dc0:[2]Ast.Node.Index=undefined;
var b_dc1:[2]Ast.Node.Index=undefined;const bc_dc0=z283(&tree,&b_dc0,da.cast_n) orelse continue;
if (!std.mem.eql(u8,bc_dc0.name,"@as") or bc_dc0.params.len!=2) continue;
const dc_outer_ty=sem.canonType(trimSrc(&tree,bc_dc0.params[0]));
if (std.mem.eql(u8,dc_outer_ty,"usize")) {
if (z225(&sem,da.cast_n)) |inner_if70| {if (z123(&sem,node,inner_if70)) {if (exactStaticType(&sem,da.peer_n,0)) |pty_if70| {
if (std.mem.eql(u8,pty_if70,"usize")) {
const sp_if70=nodeSpan(&tree,da.cast_n);
const repl_if70=try std.fmt.allocPrint(a,"({s})",.{trimSrc(&tree,inner_if70)});
if (repl_if70.len < (sp_if70.end - sp_if70.start)) {try edits.append(a,.{ .start=sp_if70.start,.end=sp_if70.end,.replacement=repl_if70,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(da.cast_n)]=true;peeled_nodes[@intFromEnum(da.peer_n)]=true;n_narrow_cmp += 1;peeled_dom_69=true;break;}}}}}continue;}
if (!std.mem.eql(u8,dc_outer_ty,"u32")) continue;
const bc_dc1=z283(&tree,&b_dc1,unwrapGrouped(&tree,bc_dc0.params[1])) orelse continue;
if (!std.mem.eql(u8,bc_dc1.name,"@bitCast") or bc_dc1.params.len!=1) continue;
const x_dc=unwrapGrouped(&tree,bc_dc1.params[0]);const pty_dc=exactStaticType(&sem,da.peer_n,0) orelse continue;
if (!std.mem.eql(u8,pty_dc,"u32")) continue;
if (z127(&sem,node,x_dc)) {const sp_dc=nodeSpan(&tree,da.cast_n);try edits.append(a,.{ .start=sp_dc.start,.end=sp_dc.end,.replacement=tree.getNodeSource(x_dc),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(da.cast_n)]=true;peeled_nodes[@intFromEnum(da.peer_n)]=true;n_narrow_cmp += 1;peeled_dom_69=true;break;}}if (peeled_dom_69) continue;}if (tag==.equal_equal or tag==.bang_equal) {const lhs,const rhs=tree.nodeData(node).node_and_node;const lu=unwrapGrouped(&tree,lhs);const ru=unwrapGrouped(&tree,rhs);if (!peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)]) {if (z112(&sem,rhs)) |rn| {if (z170(exactStaticType(&sem,lu,0))) {const sp_r=nodeSpan(&tree,rn.as_node);
try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement="null",.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });
peeled_nodes[@intFromEnum(rn.as_node)]=true;n_peer_lit += 1;continue;}} else if (z112(&sem,lhs)) |ln| {if (z170(exactStaticType(&sem,ru,0))) {const sp_l=nodeSpan(&tree,ln.as_node);
try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement="null",.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });
peeled_nodes[@intFromEnum(ln.as_node)]=true;n_peer_lit += 1;continue;}} else if (!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,node)) {
const rhs_is_null=(tree.nodeTag(ru)==.identifier and std.mem.eql(u8,trimSrc(&tree,ru),"null"));
const lhs_is_null=(tree.nodeTag(lu)==.identifier and std.mem.eql(u8,trimSrc(&tree,lu),"null"));
if (rhs_is_null or lhs_is_null) {const as_side=if (rhs_is_null) lu else ru;var b_on69:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_on69,as_side)) |bc_on69| {
if (std.mem.eql(u8,bc_on69.name,"@as") and bc_on69.params.len==2) {
const oty69=sem.canonType(trimSrc(&tree,bc_on69.params[0]));const in_on69=unwrapGrouped(&tree,bc_on69.params[1]);
const in_is_null=(tree.nodeTag(in_on69)==.identifier and std.mem.eql(u8,trimSrc(&tree,in_on69),"null"));
if (oty69.len>=2 and oty69[0]=='?' and !in_is_null and z173(&sem,in_on69) and !z42(&tree,in_on69) and !isDestInferredCastBuiltin(&tree,in_on69)) {
if (exactStaticType(&sem,in_on69,0)) |ity69| {
if (ity69.len>=2 and ity69[0]=='?') {
const sp_on69=nodeSpan(&tree,as_side);const repl_on69=try safeExprStr(a,&tree,in_on69);if (repl_on69.len < (sp_on69.end - sp_on69.start)) {try edits.append(a,.{ .start=sp_on69.start,.end=sp_on69.end,.replacement=repl_on69,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(as_side)]=true;n_peer_lit += 1;continue;}}}}}}}}}}if (tag==.builtin_call or tag==.builtin_call_comma or tag==.builtin_call_two or tag==.builtin_call_two_comma) {var b_dv:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_dv,node)) |bc_dv| {
if ((std.mem.eql(u8,bc_dv.name,"@divTrunc") or std.mem.eql(u8,bc_dv.name,"@rem") or std.mem.eql(u8,bc_dv.name,"@mod")) and bc_dv.params.len==2) {
const p0u=unwrapGrouped(&tree,bc_dv.params[0]);const p1u=unwrapGrouped(&tree,bc_dv.params[1]);if (!peeled_nodes[@intFromEnum(p0u)] and !peeled_nodes[@intFromEnum(p1u)] and !hasAnyEditInsideNode(&tree,edits.items,bc_dv.params[0])) {if (isAsNonNegLit(&sem,bc_dv.params[1])) |rl| {if (isAnyIntType(rl.ty)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,rl.lit_node))) |lv| {if (lv > 0 and fitsNonNegComptimeIntInType(&tree,rl.lit_node,rl.ty)) {if (exactStaticType(&sem,p0u,0)) |lty| {if (std.mem.eql(u8,lty,rl.ty)) {const sp_r=nodeSpan(&tree,rl.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=trimSrc(&tree,rl.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(rl.as_node)]=true;n_peer_lit += 1;continue;}}}}}} else if (!hasAnyEditInsideNode(&tree,edits.items,bc_dv.params[1])) {if (z52(&sem,p1u,0)) |ci| {if (ci.as_node) |as_n| {if (ci.val > 0 and !peeled_nodes[@intFromEnum(as_n)]) {if (exactStaticType(&sem,p0u,0)) |lty| {if (std.mem.eql(u8,lty,ci.as_ty)) {const sp_r=nodeSpan(&tree,as_n);
try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,ci.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(as_n)]=true;n_peer_lit += 1;continue;}}}}} else if (z113(&sem,bc_dv.params[1])) |nr_dv| {if (!peeled_nodes[@intFromEnum(nr_dv.as_node)] and z189(&sem,nr_dv.inner_node,p0u)) {if (exactStaticType(&sem,p0u,0)) |lty| {if (std.mem.eql(u8,lty,nr_dv.wide_ty)) {const sp_r=nodeSpan(&tree,nr_dv.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr_dv.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr_dv.as_node)]=true;n_peer_lit += 1;continue;}}}}}}}}}if ((tag==.add or tag==.sub or tag==.mul or tag==.bit_and or tag==.bit_or or tag==.bit_xor) and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z52(&sem,node,0)) |ci| {if (ci.as_node) |as_n| {if (!peeled_nodes[@intFromEnum(as_n)] and !(ci.val==-1 and hasEnclosingReturn(&tree,sem.parents,ni))) {var const_sink_ok=false;if (z60(&sem,ni)) |sink| {
if (sink.kind!=.outer_as_branch and (std.mem.eql(u8,sink.ty,ci.as_ty) or (ci.val>=0 and isAnyIntType(sink.ty) and isStrictValueSubtype(ci.as_ty,sink.ty)))) {const_sink_ok=true;}}if (!const_sink_ok) {const outer_cs=z247(&tree,sem.parents,ni);const p_cs=sem.parents[outer_cs];if (p_cs!=0 and !peeled_nodes[p_cs]) {var b_oas:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_oas,@enumFromInt(p_cs))) |bc_oas| {
if (std.mem.eql(u8,bc_oas.name,"@as") and bc_oas.params.len==2 and @intFromEnum(bc_oas.params[1])==outer_cs) {
const o_ty=sem.canonType(trimSrc(&tree,bc_oas.params[0]));if (isAnyIntType(o_ty) and (std.mem.eql(u8,o_ty,ci.as_ty) or (ci.val>=0 and isStrictValueSubtype(ci.as_ty,o_ty)))) {const_sink_ok=true;peeled_nodes[p_cs]=true;}}}}}if (const_sink_ok) {const sp_as=nodeSpan(&tree,as_n);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=try safeExprStr(a,&tree,ci.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(as_n)]=true;n_peer_lit += 1;continue;}}}}} else if ((tag==.add_wrap or tag==.sub_wrap) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const outer_cs=z247(&tree,sem.parents,ni);const p_cs=sem.parents[outer_cs];if (p_cs!=0 and !peeled_nodes[p_cs]) {var b_oas:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_oas,@enumFromInt(p_cs))) |bc_oas| {
if (std.mem.eql(u8,bc_oas.name,"@as") and bc_oas.params.len==2 and @intFromEnum(bc_oas.params[1])==outer_cs) {
const o_ty=sem.canonType(trimSrc(&tree,bc_oas.params[0]));const wlhs,const wrhs=tree.nodeData(node).node_and_node;const wru=unwrapGrouped(&tree,wrhs);if (isAsNonNegLit(&sem,wlhs)) |wll| {if (isAnyIntType(o_ty) and isAnyIntType(wll.ty) and (std.mem.eql(u8,o_ty,wll.ty) or isStrictValueSubtype(wll.ty,o_ty)) and isNonNegLitNode(&tree,wru) and !peeled_nodes[@intFromEnum(wll.as_node)]) {if (parseNonNegIntOrCharLit(trimSrc(&tree,wll.lit_node))) |lv1| {if (parseNonNegIntOrCharLit(trimSrc(&tree,wru))) |lv2| {if (z233(wll.ty)) |mv| {const ok_w=if (tag==.add_wrap) (lv1 + lv2<=mv) else (lv1>=lv2 and lv1<=mv);if (ok_w) {const sp_as=nodeSpan(&tree,wll.as_node);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=trimSrc(&tree,wll.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(wll.as_node)]=true;peeled_nodes[p_cs]=true;n_peer_lit += 1;continue;}}}}}}}}}}switch (tag) {.add,.add_wrap,.add_sat,.sub,.sub_wrap,.sub_sat,.mul,.mul_wrap,.mul_sat,.div,.mod,.bit_and,.bit_or,.bit_xor,.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,=> {const lhs,const rhs=tree.nodeData(node).node_and_node;
const lu=unwrapGrouped(&tree,lhs);const ru=unwrapGrouped(&tree,rhs);var peeled_rhs=false;if (!peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)]) {if (isAsNonNegLit(&sem,rhs)) |rl| {
const signed_div=(tag==.div or tag==.mod) and (rl.ty.len > 0 and rl.ty[0]=='i');
if (!signed_div) {if (exactStaticType(&sem,lu,0)) |lty| {const same_or_wider=std.mem.eql(u8,lty,rl.ty) or (isAnyIntType(lty) and isAnyIntType(rl.ty) and isStrictValueSubtype(rl.ty,lty) and fitsNonNegComptimeIntInType(&tree,rl.lit_node,rl.ty));
const ptr_off_ok=((tag==.add or tag==.sub) and isManyItemPtrType(lty) and (std.mem.eql(u8,rl.ty,"usize") or isStrictValueSubtype(rl.ty,"usize")) and fitsNonNegComptimeIntInType(&tree,rl.lit_node,"usize"));
if (same_or_wider or ptr_off_ok) {const sp_r=nodeSpan(&tree,rl.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=trimSrc(&tree,rl.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(rl.as_node)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}if (!peeled_rhs and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)]) {if (z111(&sem,rhs)) |rc| {const div_or_mod=(tag==.div or tag==.mod);
const signed_div=div_or_mod and (rc.ty.len > 0 and rc.ty[0]=='i');
if (!signed_div and (!div_or_mod or rc.val > 0)) {if (exactStaticType(&sem,lu,0)) |lty| {if (std.mem.eql(u8,lty,rc.ty)) {const sp_r=nodeSpan(&tree,rc.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,rc.expr_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(rc.as_node)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}if (!peeled_rhs and tag==.bit_and and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)] and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs) and !isInsideTypeOf(&tree,sem.parents,ni)) {if (isNonNegLitNode(&tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru))) |mask_v71| {if (mask_v71<=0xFF and tree.nodeTag(lu)==.sub) {const sub_l71,const sub_r71=tree.nodeData(lu).node_and_node;const sub_lu71=unwrapGrouped(&tree,sub_l71);const sub_ru71=unwrapGrouped(&tree,sub_r71);if (isNonNegLitNode(&tree,sub_ru71)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sub_ru71))) |kv71| {if (kv71<=255) {var b_as71:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_as71,sub_lu71)) |bc_as71| {
if (std.mem.eql(u8,bc_as71.name,"@as") and bc_as71.params.len==2) {
const sty71=sem.canonType(trimSrc(&tree,bc_as71.params[0]));
if (std.mem.eql(u8,sty71,"i16") or std.mem.eql(u8,sty71,"i32") or std.mem.eql(u8,sty71,"i64")) {
if (z60(&sem,ni)) |sink71| {if (sink71.kind!=.outer_as_branch and std.mem.eql(u8,sink71.ty,sty71)) {const c_u71=unwrapGrouped(&tree,bc_as71.params[1]);if (tree.nodeTag(c_u71)==.identifier) {const c_nm71=tree.getNodeSource(c_u71);if (z46(&sem,node,c_nm71)) |bds71| {if (bds71.has_lo and bds71.lo>=kv71) {const sp_c71=nodeSpan(&tree,sub_lu71);try edits.append(a,.{ .start=sp_c71.start,.end=sp_c71.end,.replacement=c_nm71,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(sub_lu71)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}}}}}}}}}}}if (!peeled_rhs and tag==.add and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)] and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs) and !isInsideTypeOf(&tree,sem.parents,ni)) {if (tree.nodeTag(ru)==.mul and !z42(&tree,lu)) {if (exactStaticType(&sem,lu,0)) |lty_m71| {
if (std.mem.eql(u8,lty_m71,"u16") or std.mem.eql(u8,lty_m71,"u32") or std.mem.eql(u8,lty_m71,"u64") or std.mem.eql(u8,lty_m71,"usize")) {
const ml71,const mr71=tree.nodeData(ru).node_and_node;const mlu71=unwrapGrouped(&tree,ml71);const mru71=unwrapGrouped(&tree,mr71);if (isNonNegLitNode(&tree,mru71)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru71))) |mv71| {if (mv71>=1 and mv71<=255) {var b_mas71:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_mas71,mlu71)) |bc_mas71| {
if (std.mem.eql(u8,bc_mas71.name,"@as") and bc_mas71.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_mas71.params[0])),lty_m71)) {
const sub_m71=unwrapGrouped(&tree,bc_mas71.params[1]);if (tree.nodeTag(sub_m71)==.sub) {const sl_m71,const sr_m71=tree.nodeData(sub_m71).node_and_node;const slu_m71=unwrapGrouped(&tree,sl_m71);const sru_m71=unwrapGrouped(&tree,sr_m71);if (tree.nodeTag(slu_m71)==.identifier and isNonNegLitNode(&tree,sru_m71)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sru_m71))) |kv_m71| {if (kv_m71<=255) {const c_nm_m71=tree.getNodeSource(slu_m71);if (z46(&sem,node,c_nm_m71)) |bds_m71| {if (bds_m71.has_lo and bds_m71.has_hi and bds_m71.lo>=kv_m71 and bds_m71.hi<=255 and ((bds_m71.hi - kv_m71) * mv71)<=255) {const sp_mas71=nodeSpan(&tree,mlu71);
const repl_mas71=try std.fmt.allocPrint(a,"({s})",.{trimSrc(&tree,sub_m71)});
if (repl_mas71.len < (sp_mas71.end - sp_mas71.start)) {try edits.append(a,.{ .start=sp_mas71.start,.end=sp_mas71.end,.replacement=repl_mas71,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(mlu71)]=true;peeled_nodes[@intFromEnum(lu)]=true;const ftok_lu71=tree.firstToken(lu);const ltok_lu71=tree.lastToken(lu);for (1..tree.nodes.len) |k_i71| {const kn71:Ast.Node.Index=@enumFromInt(k_i71);if (tree.firstToken(kn71)>=ftok_lu71 and tree.lastToken(kn71)<=ltok_lu71) {peeled_nodes[k_i71]=true;}}peeled_rhs=true;n_peer_lit += 1;}}}}}}}}}}}}}}}}if (!peeled_rhs and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)] and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs) and !isInsideTypeOf(&tree,sem.parents,ni)) {const op_ok_72c=switch (tag) {.add_wrap,.sub_wrap,.mul_wrap,.bit_or,.bit_xor,.bit_and=>true,else=>false,};if (op_ok_72c) {var side_72c:usize=0;while (side_72c < 2 and !peeled_rhs) :(side_72c += 1) {const peer_u72c=if (side_72c==0) lu else ru;const tr_u72c=if (side_72c==0) ru else lu;
if (!isAsBuiltinCallNode(&tree,peer_u72c) and !isDestInferredCastBuiltin(&tree,peer_u72c) and !z42(&tree,peer_u72c)) {if (exactStaticType(&sem,peer_u72c,0)) |pty72c| {
if (std.mem.eql(u8,pty72c,"u64") or std.mem.eql(u8,pty72c,"u32") or std.mem.eql(u8,pty72c,"usize")) {
var b_asu72:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_asu72,tr_u72c)) |bc_asu72| {
if (std.mem.eql(u8,bc_asu72.name,"@as") and bc_asu72.params.len==2) {
const uty72c=sem.canonType(trimSrc(&tree,bc_asu72.params[0]));
const mask_s72c:?[]const u8=if (std.mem.eql(u8,uty72c,"u8"))
"0xff"
else if (std.mem.eql(u8,uty72c,"u16"))
"0xffff"
else if (std.mem.eql(u8,pty72c,"u64") and std.mem.eql(u8,uty72c,"u32"))
"0xffffffff"
else
null;if (mask_s72c) |mhex72c| {var b_tru72:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tru72,unwrapGrouped(&tree,bc_asu72.params[1]))) |bc_tru72| {
if (std.mem.eql(u8,bc_tru72.name,"@truncate") and bc_tru72.params.len==1) {
const in_u64_72=unwrapGrouped(&tree,bc_tru72.params[0]);const in_tag72=tree.nodeTag(in_u64_72);const ty_src72=if (in_tag72==.shr) unwrapGrouped(&tree,tree.nodeData(in_u64_72).node_and_node[0]) else in_u64_72;const shr_ok72=if (in_tag72==.shr) isNonNegLitNode(&tree,unwrapGrouped(&tree,tree.nodeData(in_u64_72).node_and_node[1])) else true;if ((in_tag72==.identifier or in_tag72==.field_access or in_tag72==.array_access or in_tag72==.shr) and shr_ok72 and z173(&sem,ty_src72)) {if (exactStaticType(&sem,ty_src72,0)) |ity72c| {if (std.mem.eql(u8,ity72c,pty72c)) {const sp_72c=nodeSpan(&tree,tr_u72c);
const in_s72=if (in_tag72==.shr) try std.fmt.allocPrint(a,"({s})",.{trimSrc(&tree,in_u64_72)}) else trimSrc(&tree,in_u64_72);
const repl_72c=try std.fmt.allocPrint(a,"({s} & {s})",.{ in_s72,mhex72c });
if (repl_72c.len < (sp_72c.end - sp_72c.start)) {try edits.append(a,.{ .start=sp_72c.start,.end=sp_72c.end,.replacement=repl_72c,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(tr_u72c)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_nodes[@intFromEnum(ru)]=true;peeled_nodes[ni]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}}}}}}}}}}}if (!peeled_rhs and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)]) {if (z162(&sem,rhs)) |rneg| {const signed_div=(tag==.div or tag==.mod) and !isFloatType(rneg.ty);if (!signed_div and !peeled_nodes[@intFromEnum(rneg.as_node)]) {if (exactStaticType(&sem,lu,0)) |lty| {if (std.mem.eql(u8,lty,rneg.ty)) {const sp_r=nodeSpan(&tree,rneg.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=trimSrc(&tree,rneg.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(rneg.as_node)]=true;peeled_nodes[@intFromEnum(ru)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}var peeled_lhs=false;if (!peeled_rhs and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)]) {if (isAsNonNegLit(&sem,lhs)) |ll| {
const signed_div=(tag==.div or tag==.mod) and (ll.ty.len > 0 and ll.ty[0]=='i');
if (!signed_div) {if (exactStaticType(&sem,ru,0)) |rty| {if (std.mem.eql(u8,rty,ll.ty)) {const sp_l=nodeSpan(&tree,ll.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=trimSrc(&tree,ll.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ll.as_node)]=true;peeled_lhs=true;n_peer_lit += 1;}}}} else if (z111(&sem,lhs)) |lc| {
const signed_div=(tag==.div or tag==.mod) and (lc.ty.len > 0 and lc.ty[0]=='i');
if (!signed_div) {if (exactStaticType(&sem,ru,0)) |rty| {if (std.mem.eql(u8,rty,lc.ty)) {const sp_l=nodeSpan(&tree,lc.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,lc.expr_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(lc.as_node)]=true;peeled_lhs=true;n_peer_lit += 1;}}}} else if (z162(&sem,lhs)) |lneg| {const signed_div=(tag==.div or tag==.mod) and !isFloatType(lneg.ty);if (!signed_div and !peeled_nodes[@intFromEnum(lneg.as_node)]) {if (exactStaticType(&sem,ru,0)) |rty| {if (std.mem.eql(u8,rty,lneg.ty)) {const sp_l=nodeSpan(&tree,lneg.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=trimSrc(&tree,lneg.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(lneg.as_node)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_lhs=true;n_peer_lit += 1;}
} else if (tag==.sub and isNonNegLitNode(&tree,ru) and lneg.ty.len>=2 and lneg.ty[0]=='i') {
if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and std.mem.eql(u8,sink.ty,lneg.ty)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lneg.lit_node))) |lv1| {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru))) |lv2| {if (z242(lneg.ty)) |bw| {const max_neg_mag:u128=@as(u128,1) << @intCast(bw - 1);if (lv1 + lv2<=max_neg_mag) {const sp_l=nodeSpan(&tree,lneg.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=trimSrc(&tree,lneg.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(lneg.as_node)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_lhs=true;n_peer_lit += 1;}}}}}}}}}}if (!peeled_rhs and !peeled_lhs and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)]) {if (tag==.bit_xor or tag==.bit_or or tag==.bit_and or tag==.add_wrap or tag==.sub_wrap or tag==.mul_wrap) {
if (hasAncestorSinkOfType(&sem,ni,if (isAsNonNegLit(&sem,rhs)) |rl| rl.ty else if (isAsNonNegLit(&sem,lhs)) |ll| ll.ty else "")) {
if (isAsNonNegLit(&sem,rhs)) |rl| {if (fitsNonNegComptimeIntInType(&tree,rl.lit_node,rl.ty) and fitsNonNegComptimeIntInType(&tree,lu,rl.ty)) {const sp_r=nodeSpan(&tree,rl.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=trimSrc(&tree,rl.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(rl.as_node)]=true;n_peer_lit += 1;}} else if (isAsNonNegLit(&sem,lhs)) |ll| {if (fitsNonNegComptimeIntInType(&tree,ll.lit_node,ll.ty) and fitsNonNegComptimeIntInType(&tree,ru,ll.ty)) {const sp_l=nodeSpan(&tree,ll.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=trimSrc(&tree,ll.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ll.as_node)]=true;n_peer_lit += 1;}}}}}if (!peeled_rhs and !peeled_lhs and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)]) {if (z113(&sem,rhs)) |nr| {
const signed_div=(tag==.div or tag==.mod) and (nr.wide_ty.len > 0 and nr.wide_ty[0]=='i');
if (!signed_div and z189(&sem,nr.inner_node,lu) and !isAsBuiltinCallNode(&tree,lu) and !z42(&tree,lu) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (exactStaticType(&sem,lu,0)) |lty| {
if (std.mem.eql(u8,lty,nr.wide_ty) or ((std.mem.eql(u8,nr.narrow_ty,"u1") or (isUnsignedIntAtLeast2(lty) and isUnsignedIntAtLeast2(nr.wide_ty) and isUnsignedIntAtLeast2(nr.narrow_ty) and isStrictValueSubtype(nr.narrow_ty,lty))) and isStrictValueSubtype(nr.wide_ty,lty))) {
const sp_r=nodeSpan(&tree,nr.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr.as_node)]=true;peeled_nodes[@intFromEnum(lu)]=true;const ftok_lu=tree.firstToken(lu);const ltok_lu=tree.lastToken(lu);for (1..tree.nodes.len) |k_idx| {const kn:Ast.Node.Index=@enumFromInt(k_idx);if (tree.firstToken(kn)>=ftok_lu and tree.lastToken(kn)<=ltok_lu) {peeled_nodes[k_idx]=true;}}peeled_rhs=true;n_peer_lit += 1;}}}}if (!peeled_rhs) {if (z113(&sem,lhs)) |nl| {
const signed_div=(tag==.div or tag==.mod) and (nl.wide_ty.len > 0 and nl.wide_ty[0]=='i');
if (!signed_div and z189(&sem,nl.inner_node,ru) and !isAsBuiltinCallNode(&tree,ru) and !z42(&tree,ru) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (exactStaticType(&sem,ru,0)) |rty| {if (std.mem.eql(u8,rty,nl.wide_ty) or (isUnsignedIntAtLeast2(rty) and isUnsignedIntAtLeast2(nl.wide_ty) and isUnsignedIntAtLeast2(nl.narrow_ty) and isStrictValueSubtype(nl.wide_ty,rty) and isStrictValueSubtype(nl.narrow_ty,rty))) {const sp_l=nodeSpan(&tree,nl.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;peeled_nodes[@intFromEnum(ru)]=true;const ftok_ru=tree.firstToken(ru);const ltok_ru=tree.lastToken(ru);for (1..tree.nodes.len) |k_idx| {const kn:Ast.Node.Index=@enumFromInt(k_idx);if (tree.firstToken(kn)>=ftok_ru and tree.lastToken(kn)<=ltok_ru) {peeled_nodes[k_idx]=true;}}peeled_lhs=true;n_peer_lit += 1;}}}}}
if (!peeled_rhs and !peeled_lhs and !peeled_nodes[@intFromEnum(lu)] and !peeled_nodes[@intFromEnum(ru)] and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs) and !isInsideTypeOf(&tree,sem.parents,ni)) {if (z113(&sem,rhs)) |nr| {
const signed_div=(tag==.div or tag==.mod) and (nr.wide_ty.len > 0 and nr.wide_ty[0]=='i');
var b_inner_as:[2]Ast.Node.Index=undefined;const inner_is_explicit_as=if (z283(&tree,&b_inner_as,nr.inner_node)) |bc_ia|
(std.mem.eql(u8,bc_ia.name,"@as") and bc_ia.params.len==2)
else
false;const inner_tag_nr=tree.nodeTag(nr.inner_node);const rhs_rls_invariant_narrow:bool=switch (inner_tag_nr) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>blk_id:{if (sem.resolveIdent(tree.firstToken(nr.inner_node),tree.getNodeSource(nr.inner_node))) |ri_nr| {if (!ri_nr.shadowed) {
if (!ri_nr.is_param and (std.mem.indexOf(u8,ri_nr.decl.init_str,"@min")!=null or std.mem.indexOf(u8,ri_nr.decl.init_str,"@max")!=null)) break :blk_id false;
break :blk_id true;}}break :blk_id false;},.bit_and,.bit_or,.bit_xor,.shr=>blk_bw:{const bl_n,const br_n=tree.nodeData(nr.inner_node).node_and_node;break :blk_bw !isAsBuiltinCallNode(&tree,nr.inner_node) and !isAsBuiltinCallNode(&tree,bl_n) and !isAsBuiltinCallNode(&tree,br_n);},.add_wrap,.sub_wrap=>blk_aw:{const bl_n,const br_n=tree.nodeData(nr.inner_node).node_and_node;break :blk_aw isUnsignedIntAtLeast2(nr.narrow_ty) and !isAsBuiltinCallNode(&tree,nr.inner_node) and !isAsBuiltinCallNode(&tree,bl_n) and !isAsBuiltinCallNode(&tree,br_n);},.mod=>blk_md:{const bl_n,const br_n=tree.nodeData(nr.inner_node).node_and_node;break :blk_md isUnsignedIntAtLeast2(nr.narrow_ty) and !isAsBuiltinCallNode(&tree,nr.inner_node) and !isAsBuiltinCallNode(&tree,bl_n) and !isAsBuiltinCallNode(&tree,br_n);},else=>false,};const outer_da=z247(&tree,sem.parents,ni);const p_da=sem.parents[outer_da];var parent_is_dest_cast=false;if (p_da!=0) {var b_pda:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pda,@enumFromInt(p_da))) |bc_pda| {
if (std.mem.eql(u8,bc_pda.name,"@intCast")) {
parent_is_dest_cast=true;
} else if (std.mem.eql(u8,bc_pda.name,"@truncate")) {
const both_fld_i16=if (z113(&sem,lu)) |nl_chk| (tree.nodeTag(nl_chk.inner_node)==.field_access and inner_tag_nr==.field_access) else false;
if (!(tag==.sub and std.mem.eql(u8,nr.wide_ty,"i32") and both_fld_i16 and isEnclosingI16AsTruncateBitCastV38(&sem,p_da))) {
parent_is_dest_cast=true;}
} else if (std.mem.eql(u8,bc_pda.name,"@bitCast")) {
parent_is_dest_cast=true;const outer_bc=z247(&tree,sem.parents,p_da);const gp_bc=sem.parents[outer_bc];if (gp_bc!=0) {var b_gp:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_gp,@enumFromInt(gp_bc))) |bc_gp| {
if (std.mem.eql(u8,bc_gp.name,"@as") and bc_gp.params.len==2 and @intFromEnum(bc_gp.params[1])==outer_bc) {
const gp_ty=sem.canonType(trimSrc(&tree,bc_gp.params[0]));if (z82(gp_ty)) |gp_bw| {if (z82(nr.wide_ty)) |nr_bw| {if (gp_bw==nr_bw) parent_is_dest_cast=false;}}}}}}}}const structured_dual_as_ok=if (z113(&sem,lu)) |nl_l|
(!parent_is_dest_cast and isAnyIntType(nr.wide_ty) and std.mem.eql(u8,nl_l.wide_ty,nr.wide_ty) and rhs_rls_invariant_narrow and
(tree.nodeTag(nl_l.inner_node)!=.identifier or inner_tag_nr!=.identifier or
z135(&sem,ni,tag,nr.wide_ty)) and
!(tag==.add and tree.nodeTag(nl_l.inner_node)==.array_access and inner_tag_nr==.array_access))
else
false;if (!signed_div and (inner_is_explicit_as or structured_dual_as_ok) and !z42(&tree,lu) and !z42(&tree,nr.inner_node)) {if (exactStaticType(&sem,lu,0)) |lty| {if (std.mem.eql(u8,lty,nr.wide_ty)) {const sp_r=nodeSpan(&tree,nr.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr.as_node)]=true;peeled_nodes[@intFromEnum(lu)]=true;const ftok_lu2=tree.firstToken(lu);const ltok_lu2=tree.lastToken(lu);for (1..tree.nodes.len) |k_idx| {const kn:Ast.Node.Index=@enumFromInt(k_idx);if (tree.firstToken(kn)>=ftok_lu2 and tree.lastToken(kn)<=ltok_lu2) {peeled_nodes[k_idx]=true;}}peeled_rhs=true;n_peer_lit += 1;}}}}}if (!peeled_rhs and !peeled_lhs and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (z113(&sem,lhs)) |nl_c| {
const signed_div_c=(tag==.div or tag==.mod) and (nl_c.wide_ty.len > 0 and nl_c.wide_ty[0]=='i');
var b_ru:[2]Ast.Node.Index=undefined;if (!signed_div_c) {if (z283(&tree,&b_ru,ru)) |bc_ru| {
if (std.mem.eql(u8,bc_ru.name,"@as") and bc_ru.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_ru.params[0])),nl_c.wide_ty) and isDestInferredCastBuiltin(&tree,unwrapGrouped(&tree,bc_ru.params[1]))) {
if (z189(&sem,nl_c.inner_node,ru) and !z42(&tree,ru)) {const sp_l=nodeSpan(&tree,nl_c.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl_c.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_c.as_node)]=true;peeled_nodes[@intFromEnum(ru)]=true;peeled_lhs=true;n_peer_lit += 1;}}}}}if (!peeled_lhs and !peeled_rhs) {if (z113(&sem,rhs)) |nr_c| {
const signed_div_c=(tag==.div or tag==.mod) and (nr_c.wide_ty.len > 0 and nr_c.wide_ty[0]=='i');
var b_lu:[2]Ast.Node.Index=undefined;if (!signed_div_c) {if (z283(&tree,&b_lu,lu)) |bc_lu| {
if (std.mem.eql(u8,bc_lu.name,"@as") and bc_lu.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_lu.params[0])),nr_c.wide_ty) and isDestInferredCastBuiltin(&tree,unwrapGrouped(&tree,bc_lu.params[1]))) {
if (z189(&sem,nr_c.inner_node,lu) and !z42(&tree,lu)) {const sp_r=nodeSpan(&tree,nr_c.as_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=try safeExprStr(a,&tree,nr_c.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr_c.as_node)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}}if (!peeled_lhs and !peeled_rhs and (tag==.bit_or or tag==.bit_xor or tag==.bit_and or tag==.add or tag==.add_wrap or tag==.sub or tag==.sub_wrap) and z98(&tree,ru)) {const rtag_m=tree.nodeTag(ru);if (rtag_m==.bit_and or rtag_m==.bit_or or rtag_m==.bit_xor or rtag_m==.shl or rtag_m==.shr) {if (exactStaticType(&sem,lu,0)) |lty_m| {if (exactStaticType(&sem,ru,0)) |rty_m| {if (std.mem.eql(u8,lty_m,rty_m) and isUnsignedIntAtLeast2(lty_m) and !z42(&tree,lu)) {
const cand_tys_m=[_][]const u8{ "u8","u16" };
for (cand_tys_m) |cty_m| {if (!isStrictValueSubtype(cty_m,lty_m)) continue;if (try tryLowerExprToNarrowUnsigned(a,&sem,ru,cty_m,0)) |nr_m| {if (nr_m.has_runtime_type and !nr_m.may_have_high_bits_in_wide and !nr_m.had_wide_overflow and nr_m.casts_saved>=1) {const sp_r=nodeSpan(&tree,rhs);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=nr_m.code,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ru)]=true;peeled_nodes[@intFromEnum(lu)]=true;const ftok_l=tree.firstToken(lu);const ltok_l=tree.lastToken(lu);for (1..tree.nodes.len) |k_idx| {const kn:Ast.Node.Index=@enumFromInt(k_idx);if (tree.firstToken(kn)>=ftok_l and tree.lastToken(kn)<=ltok_l) {peeled_nodes[k_idx]=true;}}peeled_rhs=true;n_peer_lit += nr_m.casts_saved;break;}}}}}}}}}if (!peeled_rhs and !peeled_lhs and (tree.nodeTag(ru)==.sub or tree.nodeTag(ru)==.add or tree.nodeTag(ru)==.mul or tree.nodeTag(ru)==.bit_and or tree.nodeTag(ru)==.bit_or or tree.nodeTag(ru)==.bit_xor) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (z52(&sem,ru,0)) |ci| {if (ci.as_node) |as_n| {
if (!peeled_nodes[@intFromEnum(as_n)] and !peeled_nodes[@intFromEnum(lu)] and !z42(&tree,lu)) {if (exactStaticType(&sem,lu,0)) |lty| {if (std.mem.eql(u8,lty,ci.as_ty)) {const sp_sl=nodeSpan(&tree,as_n);try edits.append(a,.{ .start=sp_sl.start,.end=sp_sl.end,.replacement=trimSrc(&tree,ci.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(as_n)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}}if (!peeled_rhs and !peeled_lhs and (tree.nodeTag(lu)==.sub or tree.nodeTag(lu)==.add or tree.nodeTag(lu)==.mul or tree.nodeTag(lu)==.bit_and or tree.nodeTag(lu)==.bit_or or tree.nodeTag(lu)==.bit_xor) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (z52(&sem,lu,0)) |ci| {if (ci.as_node) |as_n| {if (!peeled_nodes[@intFromEnum(as_n)] and !peeled_nodes[@intFromEnum(ru)] and !z42(&tree,ru)) {if (exactStaticType(&sem,ru,0)) |rty| {if (std.mem.eql(u8,rty,ci.as_ty)) {const sp_sl=nodeSpan(&tree,as_n);try edits.append(a,.{ .start=sp_sl.start,.end=sp_sl.end,.replacement=trimSrc(&tree,ci.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });
peeled_nodes[@intFromEnum(as_n)]=true;peeled_nodes[@intFromEnum(ru)]=true;peeled_lhs=true;n_peer_lit += 1;}}}}}}if (!peeled_rhs and !peeled_lhs and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {const outer_bin_a=z247(&tree,sem.parents,ni);const p_bin_a=sem.parents[outer_bin_a];const p_tag_a:?Ast.Node.Tag=if (p_bin_a!=0) tree.nodeTag(@enumFromInt(p_bin_a)) else null;
var parent_is_cast_or_if=(p_tag_a==.@"if" or p_tag_a==.if_simple);
if (p_bin_a!=0 and !parent_is_cast_or_if) {var b_pc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_pc,@enumFromInt(p_bin_a))) |bc_pc| {
if (std.mem.eql(u8,bc_pc.name,"@truncate") or std.mem.eql(u8,bc_pc.name,"@bitCast") or std.mem.eql(u8,bc_pc.name,"@intCast")) {
parent_is_cast_or_if=true;}}}if (!parent_is_cast_or_if and ((tag==.add_wrap and tree.nodeTag(lu)==.sub_wrap) or (tag==.add and tree.nodeTag(lu)==.sub)) and isNonNegLitNode(&tree,ru)) {const sl_a,const sr_a=tree.nodeData(lu).node_and_node;const sru_a=unwrapGrouped(&tree,sr_a);if (isNonNegLitNode(&tree,sru_a)) {if (z113(&sem,sl_a)) |nl_a| {
if (!peeled_nodes[@intFromEnum(nl_a.as_node)] and (std.mem.eql(u8,nl_a.narrow_ty,"u8") or std.mem.eql(u8,nl_a.narrow_ty,"u16"))) {
if (z60(&sem,ni)) |sink_a| {if (sink_a.kind!=.outer_as_branch and std.mem.eql(u8,sink_a.ty,nl_a.wide_ty)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sru_a))) |lit_sub_a| {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru))) |lit_add_a| {const max_u_a=maxValueOfNarrowInt(nl_a.narrow_ty) orelse 0;if (z9(&sem,node,nl_a.inner_node,nl_a.narrow_ty)) |bnds_a| {if (bnds_a.lo>=lit_sub_a and (bnds_a.hi - lit_sub_a) + lit_add_a<=max_u_a) {const sp_a=nodeSpan(&tree,nl_a.as_node);try edits.append(a,.{ .start=sp_a.start,.end=sp_a.end,.replacement=try safeExprStr(a,&tree,nl_a.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_a.as_node)]=true;peeled_lhs=true;n_peer_lit += 1;}}}}}}}}}}const is_fa56a1a_inner=if (p_bin_a!=0 and (p_tag_a==.add or p_tag_a==.add_wrap))
(@intFromEnum(tree.nodeData(@enumFromInt(p_bin_a)).node_and_node[0])==outer_bin_a and isNonNegLitNode(&tree,unwrapGrouped(&tree,tree.nodeData(@enumFromInt(p_bin_a)).node_and_node[1])))
else
false;if (!peeled_lhs and !peeled_rhs and !parent_is_cast_or_if and !is_fa56a1a_inner and (tag==.sub_wrap or tag==.sub) and isNonNegLitNode(&tree,ru)) {if (z113(&sem,lhs)) |nl_b| {
if (!peeled_nodes[@intFromEnum(nl_b.as_node)] and (std.mem.eql(u8,nl_b.narrow_ty,"u8") or std.mem.eql(u8,nl_b.narrow_ty,"u16"))) {
var sink_or_peer_ok=false;if (z60(&sem,ni)) |sink_b| {
if (sink_b.kind!=.outer_as_branch and (std.mem.eql(u8,sink_b.ty,nl_b.wide_ty) or (tag==.sub_wrap and std.mem.eql(u8,sink_b.ty,"usize") and isUnsignedIntAtLeast2(nl_b.wide_ty)))) {
sink_or_peer_ok=true;}}if (!sink_or_peer_ok and (tag==.sub_wrap or tag==.sub) and p_bin_a!=0) {if (p_tag_a==.bit_or or p_tag_a==.bit_xor or p_tag_a==.bit_and or p_tag_a==.add_wrap or p_tag_a==.sub_wrap or (tag==.sub and (p_tag_a==.add or p_tag_a==.sub))) {const pl_b,const pr_b=tree.nodeData(@enumFromInt(p_bin_a)).node_and_node;const peer_b=unwrapGrouped(&tree,if (@intFromEnum(pl_b)==outer_bin_a) pr_b else pl_b);if (!isAsBuiltinCallNode(&tree,peer_b) and !isDestInferredCastBuiltin(&tree,peer_b) and !z42(&tree,peer_b)) {if (exactStaticType(&sem,peer_b,0)) |pty_b| {if (std.mem.eql(u8,pty_b,nl_b.wide_ty)) {sink_or_peer_ok=true;}}}}}if (sink_or_peer_ok) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru))) |lit_sub_b| {const max_u_b=maxValueOfNarrowInt(nl_b.narrow_ty) orelse 0;if (z9(&sem,node,nl_b.inner_node,nl_b.narrow_ty)) |bnds_b| {if (bnds_b.lo>=lit_sub_b and (bnds_b.hi - lit_sub_b)<=max_u_b) {const sp_b=nodeSpan(&tree,nl_b.as_node);try edits.append(a,.{ .start=sp_b.start,.end=sp_b.end,.replacement=try safeExprStr(a,&tree,nl_b.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_b.as_node)]=true;peeled_lhs=true;n_peer_lit += 1;}}}}}}}
if (!peeled_lhs and !peeled_rhs and !parent_is_cast_or_if and (tag==.add or tag==.add_wrap)) {const rhs_as_cand=if (isNonNegLitNode(&tree,lu)) z113(&sem,rhs) else null;const lhs_as_cand=if (rhs_as_cand==null and isNonNegLitNode(&tree,ru)) z113(&sem,lhs) else null;const nl_m_opt=if (rhs_as_cand!=null) rhs_as_cand else lhs_as_cand;const lit_m_node=if (rhs_as_cand!=null) lu else ru;if (nl_m_opt) |nl_m| {if (!peeled_nodes[@intFromEnum(nl_m.as_node)] and
(std.mem.eql(u8,nl_m.narrow_ty,"u8") or std.mem.eql(u8,nl_m.narrow_ty,"u16") or std.mem.eql(u8,nl_m.narrow_ty,"u32")) and
(isUnsignedIntAtLeast2(nl_m.wide_ty) or std.mem.eql(u8,nl_m.wide_ty,"i32") or std.mem.eql(u8,nl_m.wide_ty,"i64")) and
isStrictValueSubtype(nl_m.narrow_ty,nl_m.wide_ty) and
!z42(&tree,nl_m.inner_node) and
!isAsBuiltinCallNode(&tree,nl_m.inner_node)){if (z60(&sem,ni)) |sink_m| {if (sink_m.kind!=.outer_as_branch and
(std.mem.eql(u8,sink_m.ty,nl_m.wide_ty) or isStrictValueSubtype(nl_m.wide_ty,sink_m.ty)) and
isStrictValueSubtype(nl_m.narrow_ty,sink_m.ty)){var max_in_opt:?u128=null;const in_tag=tree.nodeTag(nl_m.inner_node);if (in_tag==.bit_and) {const al_m,const ar_m=tree.nodeData(nl_m.inner_node).node_and_node;const alu_m=unwrapGrouped(&tree,al_m);const aru_m=unwrapGrouped(&tree,ar_m);if (!isAsBuiltinCallNode(&tree,alu_m) and !isAsBuiltinCallNode(&tree,aru_m)) {if (isNonNegLitNode(&tree,aru_m)) {max_in_opt=parseNonNegIntOrCharLit(trimSrc(&tree,aru_m));} else if (isNonNegLitNode(&tree,alu_m)) {max_in_opt=parseNonNegIntOrCharLit(trimSrc(&tree,alu_m));}}} else if (in_tag==.shr) {const sl_m,const sr_m=tree.nodeData(nl_m.inner_node).node_and_node;const slu_m=unwrapGrouped(&tree,sl_m);const sru_m=unwrapGrouped(&tree,sr_m);if (!isAsBuiltinCallNode(&tree,slu_m) and isNonNegLitNode(&tree,sru_m)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sru_m))) |kv_m| {const nw_m=z242(nl_m.narrow_ty) orelse 0;const nmax_m=maxValueOfNarrowInt(nl_m.narrow_ty) orelse 0;if (kv_m > 0 and kv_m < nw_m) {max_in_opt=nmax_m >> @intCast(kv_m);}}}}if (max_in_opt) |max_in| {if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_m_node))) |lit_v| {const max_nar=maxValueOfNarrowInt(nl_m.narrow_ty) orelse 0;
if (max_in<=max_nar and lit_v<=max_nar and (lit_v + max_in)<=max_nar) {const sp_m=nodeSpan(&tree,nl_m.as_node);try edits.append(a,.{ .start=sp_m.start,.end=sp_m.end,.replacement=try safeExprStr(a,&tree,nl_m.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_m.as_node)]=true;if (rhs_as_cand!=null) peeled_rhs=true else peeled_lhs=true;n_peer_lit += 1;}}}}}}}}if (!peeled_lhs and !peeled_rhs and !parent_is_cast_or_if and tag==.bit_and and !isInsideTypeOf(&tree,sem.parents,ni)) {const lhs_as_mask=if (isNonNegLitNode(&tree,ru)) z113(&sem,lhs) else null;const rhs_as_mask=if (lhs_as_mask==null and isNonNegLitNode(&tree,lu)) z113(&sem,rhs) else null;const nl_mk_opt=if (lhs_as_mask!=null) lhs_as_mask else rhs_as_mask;const mask_lit_n=if (lhs_as_mask!=null) ru else lu;if (nl_mk_opt) |nl_mk| {if (!peeled_nodes[@intFromEnum(nl_mk.as_node)] and
(std.mem.eql(u8,nl_mk.narrow_ty,"u8") or std.mem.eql(u8,nl_mk.narrow_ty,"u16") or std.mem.eql(u8,nl_mk.narrow_ty,"u32")) and
(isUnsignedIntAtLeast2(nl_mk.wide_ty) or std.mem.eql(u8,nl_mk.wide_ty,"i32") or std.mem.eql(u8,nl_mk.wide_ty,"i64")) and
isStrictValueSubtype(nl_mk.narrow_ty,nl_mk.wide_ty) and
!z42(&tree,nl_mk.inner_node) and
!isAsBuiltinCallNode(&tree,nl_mk.inner_node) and
(switch (tree.nodeTag(nl_mk.inner_node)) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>if (sem.resolveIdent(tree.firstToken(nl_mk.inner_node),tree.getNodeSource(nl_mk.inner_node))) |ri_mk|
(!ri_mk.shadowed and (ri_mk.is_param or (std.mem.indexOf(u8,ri_mk.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri_mk.decl.init_str,"@max")==null)))
else
false,else=>false,})){if (parseNonNegIntOrCharLit(trimSrc(&tree,mask_lit_n))) |mask_v| {const max_nar_mk=maxValueOfNarrowInt(nl_mk.narrow_ty) orelse 0;if (mask_v<=max_nar_mk) {var mk_anchored=false;if (z60(&sem,ni)) |sink_mk| {if (sink_mk.kind!=.outer_as_branch and
(std.mem.eql(u8,sink_mk.ty,nl_mk.wide_ty) or isStrictValueSubtype(nl_mk.wide_ty,sink_mk.ty)) and
isStrictValueSubtype(nl_mk.narrow_ty,sink_mk.ty)){mk_anchored=true;}}if (!mk_anchored and p_bin_a!=0) {const p_node_a:Ast.Node.Index=@enumFromInt(p_bin_a);switch (p_tag_a.?) {.bit_and,.bit_or,.bit_xor,.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,.add,.add_wrap,.sub,.sub_wrap,.mul,.mul_wrap,=> {const pl_mk,const pr_mk=tree.nodeData(p_node_a).node_and_node;const peer_mk=if (@intFromEnum(pl_mk)==outer_bin_a) pr_mk else pl_mk;const peer_mk_u=unwrapGrouped(&tree,peer_mk);if (!peeled_nodes[@intFromEnum(peer_mk_u)] and !isAsBuiltinCallNode(&tree,peer_mk_u) and !z42(&tree,peer_mk_u) and !hasAnyEditInsideNode(&tree,edits.items,peer_mk)) {if (exactStaticType(&sem,peer_mk_u,0)) |pty_mk| {if ((std.mem.eql(u8,pty_mk,nl_mk.wide_ty) or (isUnsignedIntAtLeast2(pty_mk) and isUnsignedIntAtLeast2(nl_mk.wide_ty) and isStrictValueSubtype(nl_mk.wide_ty,pty_mk))) and
isStrictValueSubtype(nl_mk.narrow_ty,pty_mk)){mk_anchored=true;peeled_nodes[@intFromEnum(peer_mk_u)]=true;}}}},else=>{},}}if (mk_anchored) {const sp_mk=nodeSpan(&tree,nl_mk.as_node);try edits.append(a,.{ .start=sp_mk.start,.end=sp_mk.end,.replacement=try safeExprStr(a,&tree,nl_mk.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_mk.as_node)]=true;if (lhs_as_mask!=null) peeled_lhs=true else peeled_rhs=true;n_peer_lit += 1;}}}}}}if (!peeled_lhs and !peeled_rhs and !parent_is_cast_or_if and (tag==.bit_and or tag==.bit_or or tag==.bit_xor) and
!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)){if (z60(&sem,ni)) |sink_nbw| {if (sink_nbw.kind!=.outer_as_branch and
(std.mem.eql(u8,sink_nbw.ty,"u16") or std.mem.eql(u8,sink_nbw.ty,"u32") or std.mem.eql(u8,sink_nbw.ty,"u64") or std.mem.eql(u8,sink_nbw.ty,"i32") or std.mem.eql(u8,sink_nbw.ty,"i64"))){
const raw_nl_bw=z113(&sem,lhs);const nl_bw_opt=if (raw_nl_bw) |nl_c|
(if (std.mem.eql(u8,nl_c.wide_ty,sink_nbw.ty) and !peeled_nodes[@intFromEnum(nl_c.as_node)]) raw_nl_bw else null)
else
null;const raw_nr_bw=z113(&sem,rhs);const nr_bw_opt=if (raw_nr_bw) |nr_c|
(if (std.mem.eql(u8,nr_c.wide_ty,sink_nbw.ty) and !peeled_nodes[@intFromEnum(nr_c.as_node)]) raw_nr_bw else null)
else
null;if (nl_bw_opt!=null or nr_bw_opt!=null) {const l_eff=if (nl_bw_opt) |nl_c| nl_c.inner_node else lu;const r_eff=if (nr_bw_opt) |nr_c| nr_c.inner_node else ru;const l_ty_opt=exactStaticType(&sem,l_eff,0);const r_ty_opt=exactStaticType(&sem,r_eff,0);if (l_ty_opt!=null and r_ty_opt!=null) {const l_ty_u=l_ty_opt.?;const r_ty_u=r_ty_opt.?;
const l_sub_ok=(std.mem.eql(u8,l_ty_u,"u8") or std.mem.eql(u8,l_ty_u,"u16") or std.mem.eql(u8,l_ty_u,"u32")) and
isStrictValueSubtype(l_ty_u,sink_nbw.ty) and !z42(&tree,l_eff) and !isAsBuiltinCallNode(&tree,l_eff) and
(switch (tree.nodeTag(l_eff)) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>if (sem.resolveIdent(tree.firstToken(l_eff),tree.getNodeSource(l_eff))) |ri_l|
(!ri_l.shadowed and (ri_l.is_param or (std.mem.indexOf(u8,ri_l.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri_l.decl.init_str,"@max")==null)))
else
false,else=>false,});
const r_sub_ok=(std.mem.eql(u8,r_ty_u,"u8") or std.mem.eql(u8,r_ty_u,"u16") or std.mem.eql(u8,r_ty_u,"u32")) and
isStrictValueSubtype(r_ty_u,sink_nbw.ty) and !z42(&tree,r_eff) and !isAsBuiltinCallNode(&tree,r_eff) and
(switch (tree.nodeTag(r_eff)) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>if (sem.resolveIdent(tree.firstToken(r_eff),tree.getNodeSource(r_eff))) |ri_r|
(!ri_r.shadowed and (ri_r.is_param or (std.mem.indexOf(u8,ri_r.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri_r.decl.init_str,"@max")==null)))
else
false,else=>false,});if (l_sub_ok and r_sub_ok) {if (nl_bw_opt) |nl_c| {const sp_l_bw=nodeSpan(&tree,nl_c.as_node);try edits.append(a,.{ .start=sp_l_bw.start,.end=sp_l_bw.end,.replacement=try safeExprStr(a,&tree,nl_c.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_c.as_node)]=true;peeled_lhs=true;n_peer_lit += 1;}if (nr_bw_opt) |nr_c| {const sp_r_bw=nodeSpan(&tree,nr_c.as_node);try edits.append(a,.{ .start=sp_r_bw.start,.end=sp_r_bw.end,.replacement=try safeExprStr(a,&tree,nr_c.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr_c.as_node)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}}}if (!peeled_lhs and !peeled_rhs and !parent_is_cast_or_if and tag==.div and !isInsideTypeOf(&tree,sem.parents,ni) and isNonNegLitNode(&tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru))) |div_v| {if (div_v>=1) {if (z113(&sem,lhs)) |nl_dv| {if (!peeled_nodes[@intFromEnum(nl_dv.as_node)] and
(std.mem.eql(u8,nl_dv.narrow_ty,"u8") or std.mem.eql(u8,nl_dv.narrow_ty,"u16") or std.mem.eql(u8,nl_dv.narrow_ty,"u32")) and
isUnsignedIntAtLeast2(nl_dv.wide_ty) and
isStrictValueSubtype(nl_dv.narrow_ty,nl_dv.wide_ty) and
div_v<=(z233(nl_dv.narrow_ty) orelse 0) and
!z42(&tree,nl_dv.inner_node) and
!isAsBuiltinCallNode(&tree,nl_dv.inner_node) and
(switch (tree.nodeTag(nl_dv.inner_node)) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>if (sem.resolveIdent(tree.firstToken(nl_dv.inner_node),tree.getNodeSource(nl_dv.inner_node))) |ri_dv|
(!ri_dv.shadowed and (ri_dv.is_param or (std.mem.indexOf(u8,ri_dv.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri_dv.decl.init_str,"@max")==null)))
else
false,else=>false,})){var dv_anchored=false;if (z60(&sem,ni)) |sink_dv| {if (sink_dv.kind!=.outer_as_branch and
(std.mem.eql(u8,sink_dv.ty,nl_dv.wide_ty) or (isUnsignedIntAtLeast2(sink_dv.ty) and isStrictValueSubtype(nl_dv.wide_ty,sink_dv.ty))) and
isStrictValueSubtype(nl_dv.narrow_ty,sink_dv.ty)){dv_anchored=true;}}if (!dv_anchored and p_bin_a!=0) {const p_node_dv:Ast.Node.Index=@enumFromInt(p_bin_a);switch (p_tag_a.?) {.bit_and,.bit_or,.bit_xor,.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,.add,.add_wrap,.sub,.sub_wrap,.mul,.mul_wrap,=> {const pl_dv,const pr_dv=tree.nodeData(p_node_dv).node_and_node;const peer_dv=if (@intFromEnum(pl_dv)==outer_bin_a) pr_dv else pl_dv;const peer_dv_u=unwrapGrouped(&tree,peer_dv);if (!peeled_nodes[@intFromEnum(peer_dv_u)] and !isAsBuiltinCallNode(&tree,peer_dv_u) and !z42(&tree,peer_dv_u) and !hasAnyEditInsideNode(&tree,edits.items,peer_dv)) {if (exactStaticType(&sem,peer_dv_u,0)) |pty_dv| {if ((std.mem.eql(u8,pty_dv,nl_dv.wide_ty) or (isUnsignedIntAtLeast2(pty_dv) and isStrictValueSubtype(nl_dv.wide_ty,pty_dv))) and
isStrictValueSubtype(nl_dv.narrow_ty,pty_dv)){dv_anchored=true;peeled_nodes[@intFromEnum(peer_dv_u)]=true;}}}},else=>{},}}if (dv_anchored) {const sp_dv=nodeSpan(&tree,nl_dv.as_node);try edits.append(a,.{ .start=sp_dv.start,.end=sp_dv.end,.replacement=try safeExprStr(a,&tree,nl_dv.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_dv.as_node)]=true;peeled_lhs=true;n_peer_lit += 1;}}}}}}if (!peeled_lhs and !peeled_rhs and !parent_is_cast_or_if and tag==.bit_and and
!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)){const mask_on_rhs=isNonNegLitNode(&tree,ru);const mask_on_lhs=!mask_on_rhs and isNonNegLitNode(&tree,lu);if (mask_on_rhs or mask_on_lhs) {const wrap_u=if (mask_on_rhs) lu else ru;const mask_lit_u=if (mask_on_rhs) ru else lu;const wtag=tree.nodeTag(wrap_u);if ((wtag==.add_wrap or wtag==.sub_wrap or wtag==.mul_wrap) and !peeled_nodes[@intFromEnum(wrap_u)]) {const wl_m,const wr_m=tree.nodeData(wrap_u).node_and_node;const wlu_m=unwrapGrouped(&tree,wl_m);const wru_m=unwrapGrouped(&tree,wr_m);const nl_wl=if (isNonNegLitNode(&tree,wru_m)) z113(&sem,wl_m) else null;const nl_wr=if (nl_wl==null and (wtag==.add_wrap or wtag==.mul_wrap) and isNonNegLitNode(&tree,wlu_m)) z113(&sem,wr_m) else null;const nl_mw_opt=if (nl_wl!=null) nl_wl else nl_wr;const k_lit_u=if (nl_wl!=null) wru_m else wlu_m;if (nl_mw_opt) |nl_mw| {if (!peeled_nodes[@intFromEnum(nl_mw.as_node)] and
(std.mem.eql(u8,nl_mw.narrow_ty,"u8") or std.mem.eql(u8,nl_mw.narrow_ty,"u16") or std.mem.eql(u8,nl_mw.narrow_ty,"u32")) and
isUnsignedIntAtLeast2(nl_mw.wide_ty) and
isStrictValueSubtype(nl_mw.narrow_ty,nl_mw.wide_ty) and
!z42(&tree,nl_mw.inner_node) and
!isAsBuiltinCallNode(&tree,nl_mw.inner_node) and
(switch (tree.nodeTag(nl_mw.inner_node)) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>if (sem.resolveIdent(tree.firstToken(nl_mw.inner_node),tree.getNodeSource(nl_mw.inner_node))) |ri_mw|
(!ri_mw.shadowed and (ri_mw.is_param or (std.mem.indexOf(u8,ri_mw.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri_mw.decl.init_str,"@max")==null)))
else
false,else=>false,})){if (z60(&sem,ni)) |sink_mw| {if (sink_mw.kind!=.outer_as_branch and
(std.mem.eql(u8,sink_mw.ty,nl_mw.wide_ty) or isStrictValueSubtype(nl_mw.wide_ty,sink_mw.ty)) and
isStrictValueSubtype(nl_mw.narrow_ty,sink_mw.ty)){const max_nar_mw=maxValueOfNarrowInt(nl_mw.narrow_ty) orelse 0;if (parseNonNegIntOrCharLit(trimSrc(&tree,k_lit_u))) |kv_mw| {if (parseNonNegIntOrCharLit(trimSrc(&tree,mask_lit_u))) |mv_mw| {if (kv_mw<=max_nar_mw and mv_mw<=max_nar_mw) {const sp_mw=nodeSpan(&tree,nl_mw.as_node);try edits.append(a,.{ .start=sp_mw.start,.end=sp_mw.end,.replacement=try safeExprStr(a,&tree,nl_mw.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_mw.as_node)]=true;peeled_nodes[@intFromEnum(wrap_u)]=true;if (mask_on_rhs) peeled_lhs=true else peeled_rhs=true;n_peer_lit += 1;}}}}}}}}}}if (!peeled_lhs and !peeled_rhs and (tag==.div or tag==.mod) and
!isInsideTypeOf(&tree,sem.parents,ni) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)){if (z113(&sem,lhs)) |nl_sz| {if (!peeled_nodes[@intFromEnum(nl_sz.as_node)] and !peeled_nodes[@intFromEnum(ru)] and
(std.mem.eql(u8,nl_sz.narrow_ty,"u8") or std.mem.eql(u8,nl_sz.narrow_ty,"u16") or std.mem.eql(u8,nl_sz.narrow_ty,"u32")) and
isUnsignedIntAtLeast2(nl_sz.wide_ty) and
isStrictValueSubtype(nl_sz.narrow_ty,nl_sz.wide_ty) and
!z42(&tree,nl_sz.inner_node) and
!z42(&tree,ru) and
!isAsBuiltinCallNode(&tree,nl_sz.inner_node) and
(switch (tree.nodeTag(nl_sz.inner_node)) {.field_access,.array_access,.deref,.unwrap_optional=>true,.identifier=>if (sem.resolveIdent(tree.firstToken(nl_sz.inner_node),tree.getNodeSource(nl_sz.inner_node))) |ri_sz|
(!ri_sz.shadowed and (ri_sz.is_param or (std.mem.indexOf(u8,ri_sz.decl.init_str,"@min")==null and std.mem.indexOf(u8,ri_sz.decl.init_str,"@max")==null)))
else
false,else=>false,})){if (z230(&sem,ru)) |sz_peer| {if (std.mem.eql(u8,sz_peer.wide_ty,nl_sz.wide_ty)) {const sp_sz=nodeSpan(&tree,nl_sz.as_node);try edits.append(a,.{ .start=sp_sz.start,.end=sp_sz.end,.replacement=try safeExprStr(a,&tree,nl_sz.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_sz.as_node)]=true;peeled_nodes[@intFromEnum(ru)]=true;const ftok_ru_sz=tree.firstToken(ru);const ltok_ru_sz=tree.lastToken(ru);for (1..tree.nodes.len) |k_idx| {const kn:Ast.Node.Index=@enumFromInt(k_idx);if (tree.firstToken(kn)>=ftok_ru_sz and tree.lastToken(kn)<=ltok_ru_sz) {peeled_nodes[k_idx]=true;}}peeled_lhs=true;n_peer_lit += 1;}}}}}if (!peeled_lhs and !peeled_rhs and (tag==.bit_and or tag==.bit_or or tag==.bit_xor or tag==.add_wrap or tag==.sub_wrap)) {if (z113(&sem,lhs)) |nl_d2| {if (!peeled_nodes[@intFromEnum(nl_d2.as_node)] and !peeled_nodes[@intFromEnum(ru)] and
(std.mem.eql(u8,nl_d2.narrow_ty,"u8") or std.mem.eql(u8,nl_d2.narrow_ty,"u16")) and
isUnsignedIntAtLeast2(nl_d2.wide_ty) and !z42(&tree,nl_d2.inner_node) and !z42(&tree,ru)){var fixed_peer_as:?Ast.Node.Index=null;if (tree.nodeTag(ru)==.bit_not) {const not_sub=unwrapGrouped(&tree,tree.nodeData(ru).node);if (isAsNonNegLit(&sem,not_sub)) |not_as| {if (std.mem.eql(u8,not_as.ty,nl_d2.wide_ty)) fixed_peer_as=not_as.as_node;}} else if (tree.fullIf(ru)) |r_fi| {if (r_fi.ast.else_expr.unwrap()) |r_el| {const r_tu=unwrapGrouped(&tree,r_fi.ast.then_expr);const r_eu=unwrapGrouped(&tree,r_el);if (isAsNonNegLit(&sem,r_tu)) |t_as| {if (std.mem.eql(u8,t_as.ty,nl_d2.wide_ty) and isNonNegLitNode(&tree,r_eu)) fixed_peer_as=t_as.as_node;} else if (isAsNonNegLit(&sem,r_eu)) |e_as| {if (std.mem.eql(u8,e_as.ty,nl_d2.wide_ty) and isNonNegLitNode(&tree,r_tu)) fixed_peer_as=e_as.as_node;}}}if (fixed_peer_as) |fp_as| {if (!peeled_nodes[@intFromEnum(fp_as)]) {const sp_d2=nodeSpan(&tree,nl_d2.as_node);try edits.append(a,.{ .start=sp_d2.start,.end=sp_d2.end,.replacement=try safeExprStr(a,&tree,nl_d2.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_d2.as_node)]=true;peeled_nodes[@intFromEnum(ru)]=true;peeled_nodes[@intFromEnum(fp_as)]=true;
peeled_lhs=true;n_peer_lit += 1;}}}}}if (!peeled_lhs and !peeled_rhs and (tag==.bit_and or tag==.bit_or or tag==.bit_xor or tag==.add_wrap or tag==.sub_wrap or tag==.mul_wrap or tag==.div or tag==.mod) and tree.nodeTag(lu)==.bit_not) {if (z113(&sem,rhs)) |nr_d2| {if (!peeled_nodes[@intFromEnum(nr_d2.as_node)] and !peeled_nodes[@intFromEnum(lu)] and
(std.mem.eql(u8,nr_d2.narrow_ty,"u8") or std.mem.eql(u8,nr_d2.narrow_ty,"u16") or std.mem.eql(u8,nr_d2.narrow_ty,"u32")) and
isUnsignedIntAtLeast2(nr_d2.wide_ty) and isStrictValueSubtype(nr_d2.narrow_ty,nr_d2.wide_ty) and
!z42(&tree,nr_d2.inner_node) and !isAsBuiltinCallNode(&tree,nr_d2.inner_node)){const not_sub_l=unwrapGrouped(&tree,tree.nodeData(lu).node);if (isAsNonNegLit(&sem,not_sub_l)) |not_as_l| {if (std.mem.eql(u8,not_as_l.ty,nr_d2.wide_ty) and !peeled_nodes[@intFromEnum(not_as_l.as_node)]) {const sp_d2r=nodeSpan(&tree,nr_d2.as_node);try edits.append(a,.{ .start=sp_d2r.start,.end=sp_d2r.end,.replacement=try safeExprStr(a,&tree,nr_d2.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nr_d2.as_node)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_nodes[@intFromEnum(not_as_l.as_node)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}}if (!peeled_rhs and !peeled_lhs and (tag==.less_than or tag==.greater_or_equal or tag==.less_or_equal or tag==.greater_than) and
!hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs) and
!isInsideTypeOf(&tree,sem.parents,ni)){if (tree.nodeTag(lu)==.sub_wrap and isNonNegLitNode(&tree,ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ru))) |k2_v| {if (k2_v > 0) {const sub_l,const sub_r=tree.nodeData(lu).node_and_node;const sub_lu=unwrapGrouped(&tree,sub_l);const sub_ru=unwrapGrouped(&tree,sub_r);if (isNonNegLitNode(&tree,sub_ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sub_ru))) |k1_v| {var cand_as=sub_lu;var or_mask_v:?u128=null;if (tree.nodeTag(sub_lu)==.bit_or) {const or_l,const or_r=tree.nodeData(sub_lu).node_and_node;const or_ru=unwrapGrouped(&tree,or_r);if (isNonNegLitNode(&tree,or_ru)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,or_ru))) |mv_or| {cand_as=unwrapGrouped(&tree,or_l);or_mask_v=mv_or;}}}var b_rc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_rc,cand_as)) |bc_rc| {
if (std.mem.eql(u8,bc_rc.name,"@as") and bc_rc.params.len==2 and !peeled_nodes[@intFromEnum(cand_as)]) {
const wide_ty=sem.canonType(trimSrc(&tree,bc_rc.params[0]));if (isUnsignedIntAtLeast2(wide_ty)) {const inner_x=unwrapGrouped(&tree,bc_rc.params[1]);if (exactStaticType(&sem,inner_x,0)) |x_ty| {
if (std.mem.eql(u8,x_ty,"u8") or std.mem.eql(u8,x_ty,"u16")) {
const w_wide=z242(wide_ty) orelse 0;const w_nar=z242(x_ty) orelse 0;if (w_wide > w_nar) {
const max_n:u128=if (std.mem.eql(u8,x_ty,"u8")) 255 else 65535;
const or_ok=if (or_mask_v) |mv_o| (mv_o<=max_n) else true;const lim_sum:u128=if (tag==.less_than or tag==.greater_or_equal) max_n + 1 else max_n;if (or_ok and (k1_v + k2_v)<=lim_sum) {const sp_as=nodeSpan(&tree,cand_as);const repl_x=try safeExprStr(a,&tree,inner_x);try edits.append(a,.{ .start=sp_as.start,.end=sp_as.end,.replacement=repl_x,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(cand_as)]=true;peeled_lhs=true;n_peer_lit += 1;}}}}}}}}}}}}}if (!peeled_rhs and !peeled_lhs and (tag==.equal_equal or tag==.bang_equal) and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (isAsNonNegLit(&sem,lhs)) |ll_c| {if (isAnyIntType(ll_c.ty) and isNonNegLitNode(&tree,ru) and
fitsNonNegComptimeIntInType(&tree,ll_c.lit_node,ll_c.ty) and
fitsNonNegComptimeIntInType(&tree,ru,ll_c.ty)){const sp_l=nodeSpan(&tree,ll_c.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=trimSrc(&tree,ll_c.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ll_c.as_node)]=true;peeled_lhs=true;n_peer_lit += 1;}}}if (!peeled_rhs and !peeled_lhs and tag!=.div and tag!=.mul and !hasAnyEditInsideNode(&tree,edits.items,lhs) and !hasAnyEditInsideNode(&tree,edits.items,rhs)) {if (z110(&sem,rhs)) |rc| {if (!peeled_nodes[@intFromEnum(rc.as_node)] and !peeled_nodes[@intFromEnum(lu)] and !z42(&tree,lu)) {if (exactStaticType(&sem,lu,0)) |lty| {if (std.mem.eql(u8,lty,rc.ty)) {const sp_r=nodeSpan(&tree,rc.as_node);const repl=try safeExprStr(a,&tree,rc.inner_node);try edits.append(a,.{ .start=sp_r.start,.end=sp_r.end,.replacement=repl,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(rc.as_node)]=true;peeled_nodes[@intFromEnum(lu)]=true;peeled_rhs=true;n_peer_lit += 1;}}}}}}if (!peeled_rhs and !peeled_lhs and (tag==.bit_and or tag==.bit_or or tag==.bit_xor) and !hasAnyEditInsideNode(&tree,edits.items,node)) {const nl_cand=if (z113(&sem,lhs)) |nl_l|
(if (isNonNegLitNode(&tree,ru)) nl_l else null)
else if (z113(&sem,rhs)) |nl_r|
(if (isNonNegLitNode(&tree,lu)) nl_r else null)
else
null;const lit_side:Ast.Node.Index=if (z113(&sem,lhs)!=null) ru else lu;if (nl_cand) |nl| {if (isUnsignedIntAtLeast2(nl.wide_ty) and isUnsignedIntAtLeast2(nl.narrow_ty) and isNonNegLitNode(&tree,lit_side)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,lit_side))) |lv| {if (maxValueOfNarrowInt(nl.narrow_ty)) |mv| {if (lv<=mv) {var anchored_wide=false;if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and (std.mem.eql(u8,sink.ty,nl.wide_ty) or isStrictValueSubtype(nl.wide_ty,sink.ty))) anchored_wide=true;}if (!anchored_wide) {const outer_b=z247(&tree,sem.parents,ni);const p_b=sem.parents[outer_b];if (p_b!=0) {var b_tr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr,@enumFromInt(p_b))) |bc_tr| {
if (std.mem.eql(u8,bc_tr.name,"@as") and bc_tr.params.len==2 and @intFromEnum(bc_tr.params[1])==outer_b and !peeled_nodes[p_b]) {
const outer_as_ty=sem.canonType(trimSrc(&tree,bc_tr.params[0]));if (std.mem.eql(u8,outer_as_ty,nl.wide_ty) or isStrictValueSubtype(nl.wide_ty,outer_as_ty)) anchored_wide=true;
} else if (std.mem.eql(u8,bc_tr.name,"@truncate") and bc_tr.params.len==1) {
if (z60(&sem,p_b)) |tsink| {if (z242(tsink.ty)) |tw| {if (z242(nl.narrow_ty)) |nw| {if (nw>=tw) anchored_wide=true;}}}}}const p_tag=tree.nodeTag(@enumFromInt(p_b));switch (p_tag) {.bit_and,.bit_or,.bit_xor,.add,.add_wrap,.sub,.sub_wrap=>{const plhs,const prhs=tree.nodeData(@enumFromInt(p_b)).node_and_node;const peer=if (@intFromEnum(plhs)==outer_b) prhs else plhs;const peer_u=unwrapGrouped(&tree,peer);if (!peeled_nodes[@intFromEnum(peer_u)] and !isAsBuiltinCallNode(&tree,peer_u) and !z42(&tree,peer_u) and !hasAnyEditInsideNode(&tree,edits.items,peer)) {if (exactStaticType(&sem,peer_u,0)) |pty| {if (std.mem.eql(u8,pty,nl.wide_ty)) anchored_wide=true;}}},else=>{},}}}if (anchored_wide) {const sp_l=nodeSpan(&tree,nl.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;peeled_nodes[ni]=true;n_peer_lit += 1;}}}}}}}},.shl,.shr=>{const lhs,const rhs=tree.nodeData(node).node_and_node;const lu=unwrapGrouped(&tree,lhs);const ru=unwrapGrouped(&tree,rhs);if (!peeled_nodes[@intFromEnum(lu)]) {if (isAsNonNegLit(&sem,lhs)) |ll| {
if (isAnyIntType(ll.ty)) {const outer_sh=z247(&tree,sem.parents,ni);const p_sh=sem.parents[outer_sh];const p_tag:Ast.Node.Tag=if (p_sh!=0) tree.nodeTag(@enumFromInt(p_sh)) else .root;if (p_tag!=.bit_not) {if (parseNonNegIntOrCharLit(trimSrc(&tree,ll.lit_node))) |lv1| {if (z233(ll.ty)) |mv| {if (lv1<=mv) {const lv2_opt:?u128=if (isNonNegLitNode(&tree,ru))
parseNonNegIntOrCharLit(trimSrc(&tree,ru))
else
z56(&sem,ru,0);if (lv2_opt) |lv2| {if (z242(ll.ty)) |min_w| {
const is_signed_ll=(ll.ty.len > 0 and ll.ty[0]=='i');
const shift_ok=if (tag==.shl)
(if (is_signed_ll)
(min_w>=2 and lv2 < min_w - 1 and lv2 < 63 and lv1<=(mv >> @intCast(lv2)))
else
(lv2 < min_w and lv2 < 64 and lv1<=(mv >> @intCast(lv2))))
else
(lv2 < min_w);if (shift_ok) {var anchored=hasShiftSinkAnchorOfType(&sem,ni,ll.ty);if (!anchored and p_sh!=0) {switch (p_tag) {.bit_and,.bit_or,.bit_xor,.equal_equal,.bang_equal,.less_than,.less_or_equal,.greater_than,.greater_or_equal,.add,.add_wrap,.sub,.sub_wrap,.mul,.mul_wrap,=> {const plhs,const prhs=tree.nodeData(@enumFromInt(p_sh)).node_and_node;const peer=if (@intFromEnum(plhs)==outer_sh) prhs else plhs;if (!peeled_nodes[@intFromEnum(unwrapGrouped(&tree,peer))]) {if (exactStaticType(&sem,peer,0)) |pty| {if (std.mem.eql(u8,pty,ll.ty) or (isUnsignedIntAtLeast2(ll.ty) and isUnsignedIntAtLeast2(pty) and isStrictValueSubtype(ll.ty,pty))) {anchored=true;}}}},else=>{},}}if (anchored) {const sp_l=nodeSpan(&tree,ll.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=trimSrc(&tree,ll.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ll.as_node)]=true;n_peer_lit += 1;}}}}}}}}}}}if (tag==.shr and !peeled_nodes[@intFromEnum(lu)] and !hasAnyEditInsideNode(&tree,edits.items,node)) {if (z113(&sem,lhs)) |nl| {if (isUnsignedIntAtLeast2(nl.wide_ty) and isUnsignedIntAtLeast2(nl.narrow_ty)) {var sh_max_opt:?u128=null;
if (isNonNegLitNode(&tree,ru)) {sh_max_opt=parseNonNegIntOrCharLit(trimSrc(&tree,ru));} else {var b_shc:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_shc,ru)) |bc_shc| {
if (std.mem.eql(u8,bc_shc.name,"@intCast") and bc_shc.params.len==1) {
const sub_p=unwrapGrouped(&tree,bc_shc.params[0]);if (tree.nodeTag(sub_p)==.sub_wrap) {const sl_p,const sr_p=tree.nodeData(sub_p).node_and_node;const slu_p=unwrapGrouped(&tree,sl_p);const sru_p=unwrapGrouped(&tree,sr_p);if (isNonNegLitNode(&tree,slu_p)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,slu_p))) |kv_p| {if (z216(&sem,sru_p,kv_p)) {sh_max_opt=kv_p;}}}}}}}if (sh_max_opt) |k_v| {if (z242(nl.narrow_ty)) |narrow_w| {if (k_v < narrow_w) {const outer_sh=z247(&tree,sem.parents,ni);const p_sh=sem.parents[outer_sh];var anchored_shr=false;if (p_sh!=0) {const p_tag=tree.nodeTag(@enumFromInt(p_sh));if (p_tag==.bit_and or p_tag==.bit_or or p_tag==.bit_xor) {const plhs,const prhs=tree.nodeData(@enumFromInt(p_sh)).node_and_node;const peer=if (@intFromEnum(plhs)==outer_sh) prhs else plhs;const peer_u=unwrapGrouped(&tree,peer);if (isNonNegLitNode(&tree,peer_u)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,peer_u))) |lv2| {if (maxValueOfNarrowInt(nl.narrow_ty)) |mv| {if (lv2<=mv) {if (z60(&sem,p_sh)) |sink| {if (sink.kind!=.outer_as_branch and (std.mem.eql(u8,sink.ty,nl.wide_ty) or isStrictValueSubtype(nl.narrow_ty,sink.ty))) {anchored_shr=true;}}if (!anchored_shr) {
const outer_b=z247(&tree,sem.parents,p_sh);const gp=sem.parents[outer_b];if (gp!=0) {const gp_tag=tree.nodeTag(@enumFromInt(gp));if ((gp_tag==.equal_equal or gp_tag==.bang_equal) and p_tag==.bit_and) {const gl,const gr=tree.nodeData(@enumFromInt(gp)).node_and_node;const gpeer=unwrapGrouped(&tree,if (@intFromEnum(gl)==outer_b) gr else gl);if (isNonNegLitNode(&tree,gpeer)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,gpeer))) |glv| {if (glv<=mv) anchored_shr=true;}}}var b_tr:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_tr,@enumFromInt(gp))) |bc_tr| {
if (std.mem.eql(u8,bc_tr.name,"@truncate") and bc_tr.params.len==1) {
if (z60(&sem,gp)) |tsink| {if (z242(tsink.ty)) |tw| {if (narrow_w>=tw) anchored_shr=true;}}}}}}}}}}}}if (anchored_shr) {const sp_l=nodeSpan(&tree,nl.as_node);try edits.append(a,.{ .start=sp_l.start,.end=sp_l.end,.replacement=try safeExprStr(a,&tree,nl.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl.as_node)]=true;peeled_nodes[ni]=true;n_peer_lit += 1;}}}}}}if (!peeled_nodes[@intFromEnum(lu)]) {var b_asz2:[2]Ast.Node.Index=undefined;var b_ic2:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_asz2,lu)) |bc_asz2| {if (z283(&tree,&b_ic2,ru)) |bc_ic2| {
if (std.mem.eql(u8,bc_asz2.name,"@as") and bc_asz2.params.len==2 and
std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_asz2.params[0])),"usize") and
std.mem.eql(u8,bc_ic2.name,"@intCast") and bc_ic2.params.len==1){
const x_u32_2=unwrapGrouped(&tree,bc_asz2.params[1]);const ic_arg2=unwrapGrouped(&tree,bc_ic2.params[0]);if (!isDestInferredCastBuiltin(&tree,x_u32_2) and !z42(&tree,x_u32_2)) {if (exactStaticType(&sem,x_u32_2,0)) |x_ty2| {
if (std.mem.eql(u8,x_ty2,"u32") and tree.nodeTag(ic_arg2)==.bit_and) {
_,const mr2=tree.nodeData(ic_arg2).node_and_node;const mru2=unwrapGrouped(&tree,mr2);if (isNonNegLitNode(&tree,mru2)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,mru2))) |mv2| {if (mv2 < 32) {const outer_sh2=z247(&tree,sem.parents,ni);const p_sh2=sem.parents[outer_sh2];if (p_sh2!=0 and tree.nodeTag(@enumFromInt(p_sh2))==.bit_and) {const pl2,const pr2=tree.nodeData(@enumFromInt(p_sh2)).node_and_node;const peer2=unwrapGrouped(&tree,if (@intFromEnum(pl2)==outer_sh2) pr2 else pl2);if (isNonNegLitNode(&tree,peer2) and (parseNonNegIntOrCharLit(trimSrc(&tree,peer2)) orelse 0)<=0xFFFFFFFF) {const sp_l2=nodeSpan(&tree,lu);try edits.append(a,.{ .start=sp_l2.start,.end=sp_l2.end,.replacement=try safeExprStr(a,&tree,x_u32_2),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(lu)]=true;peeled_nodes[ni]=true;n_peer_lit += 1;}}}}}}}}}}}}}
}, .@"switch",.switch_comma => {
if (!hasAnyEditInsideNode(&tree,edits.items,node)) {const sw=tree.switchFull(node);const cond_sw=unwrapGrouped(&tree,sw.ast.condition);const sw_cand=blk_sw:{if (z113(&sem,cond_sw)) |nl_sw| {
if ((std.mem.eql(u8,nl_sw.narrow_ty,"u8") or std.mem.eql(u8,nl_sw.narrow_ty,"u16")) and isAnyIntType(nl_sw.wide_ty)) {
break :blk_sw nl_sw;}} else if (tree.nodeTag(cond_sw)==.bit_and) {const sl_sw,const sr_sw=tree.nodeData(cond_sw).node_and_node;const sru_sw=unwrapGrouped(&tree,sr_sw);if (isNonNegLitNode(&tree,sru_sw)) {if (z113(&sem,sl_sw)) |nl_sw| {
if ((std.mem.eql(u8,nl_sw.narrow_ty,"u8") or std.mem.eql(u8,nl_sw.narrow_ty,"u16")) and isAnyIntType(nl_sw.wide_ty)) {
const max_sw=maxValueOfNarrowInt(nl_sw.narrow_ty) orelse 0;if ((parseNonNegIntOrCharLit(trimSrc(&tree,sru_sw)) orelse (max_sw + 1))<=max_sw) {break :blk_sw nl_sw;}}}}}break :blk_sw null;};if (sw_cand) |nl_sw| {if (!peeled_nodes[@intFromEnum(nl_sw.as_node)] and !z42(&tree,nl_sw.inner_node) and sw.ast.cases.len>=2) {const max_sw=maxValueOfNarrowInt(nl_sw.narrow_ty) orelse 0;var all_cases_fit=true;var has_else_prong=false;for (sw.ast.cases) |case_n| {if (tree.fullSwitchCase(case_n)) |sc| {if (sc.payload_token!=null) {all_cases_fit=false;break;}if (sc.ast.values.len==0) {has_else_prong=true;} else {for (sc.ast.values) |vn| {const vnu=unwrapGrouped(&tree,vn);if (!isNonNegLitNode(&tree,vnu)) {all_cases_fit=false;break;}const lv_sw=parseNonNegIntOrCharLit(trimSrc(&tree,vnu)) orelse {all_cases_fit=false;break;};if (lv_sw > max_sw) {all_cases_fit=false;break;}}}} else {all_cases_fit=false;break;}if (!all_cases_fit) break;}if (all_cases_fit and has_else_prong) {const sp_sw=nodeSpan(&tree,nl_sw.as_node);try edits.append(a,.{ .start=sp_sw.start,.end=sp_sw.end,.replacement=try safeExprStr(a,&tree,nl_sw.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });
peeled_nodes[@intFromEnum(nl_sw.as_node)]=true;n_peer_lit += 1;}}}}
}, .@"if",.if_simple => {
if (tree.fullIf(node)) |fi| {if (fi.ast.else_expr.unwrap()) |else_n| {const tu=unwrapGrouped(&tree,fi.ast.then_expr);const eu=unwrapGrouped(&tree,else_n);var peeled_else=false;if (!peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {if (isAsNonNegLit(&sem,else_n)) |el| {if (exactStaticType(&sem,tu,0)) |tty| {if (std.mem.eql(u8,tty,el.ty)) {const sp_e=nodeSpan(&tree,el.as_node);try edits.append(a,.{ .start=sp_e.start,.end=sp_e.end,.replacement=trimSrc(&tree,el.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(el.as_node)]=true;peeled_else=true;n_peer_lit += 1;}}} else if (z110(&sem,else_n)) |ec| {if (exactStaticType(&sem,tu,0)) |tty| {if (std.mem.eql(u8,tty,ec.ty)) {const sp_e=nodeSpan(&tree,ec.as_node);const repl=try safeExprStr(a,&tree,ec.inner_node);try edits.append(a,.{ .start=sp_e.start,.end=sp_e.end,.replacement=repl,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ec.as_node)]=true;peeled_else=true;n_peer_lit += 1;}}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {if (z162(&sem,else_n)) |eneg| {
if (!peeled_nodes[@intFromEnum(eneg.as_node)] and !hasEnclosingReturn(&tree,sem.parents,ni)) {if (exactStaticType(&sem,tu,0)) |tty| {if (std.mem.eql(u8,tty,eneg.ty)) {const sp_e=nodeSpan(&tree,eneg.as_node);try edits.append(a,.{ .start=sp_e.start,.end=sp_e.end,.replacement=trimSrc(&tree,eneg.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(eneg.as_node)]=true;peeled_nodes[@intFromEnum(eu)]=true;peeled_else=true;n_peer_lit += 1;}}}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {if (isAsNonNegLit(&sem,fi.ast.then_expr)) |tl| {if (exactStaticType(&sem,eu,0)) |ety| {if (std.mem.eql(u8,ety,tl.ty)) {const sp_t=nodeSpan(&tree,tl.as_node);try edits.append(a,.{ .start=sp_t.start,.end=sp_t.end,.replacement=trimSrc(&tree,tl.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(tl.as_node)]=true;peeled_else=true;n_peer_lit += 1;}}} else if (z162(&sem,fi.ast.then_expr)) |tneg| {
const tneg_is_minus1=std.mem.eql(u8,trimSrc(&tree,tneg.lit_node),"1") or std.mem.eql(u8,trimSrc(&tree,tneg.lit_node),"-1");
if (!peeled_nodes[@intFromEnum(tneg.as_node)] and !(tneg_is_minus1 and hasEnclosingReturn(&tree,sem.parents,ni))) {if (exactStaticType(&sem,eu,0)) |ety| {if (std.mem.eql(u8,ety,tneg.ty)) {const sp_t=nodeSpan(&tree,tneg.as_node);try edits.append(a,.{ .start=sp_t.start,.end=sp_t.end,.replacement=trimSrc(&tree,tneg.lit_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(tneg.as_node)]=true;peeled_nodes[@intFromEnum(tu)]=true;peeled_else=true;n_peer_lit += 1;}}}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {if (z112(&sem,else_n)) |en| {if (z170(exactStaticType(&sem,tu,0))) {const sp_e=nodeSpan(&tree,en.as_node);
try edits.append(a,.{ .start=sp_e.start,.end=sp_e.end,.replacement="null",.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });
peeled_nodes[@intFromEnum(en.as_node)]=true;peeled_else=true;n_peer_lit += 1;}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {var cand_as_n:?Ast.Node.Index=null;var cand_lit_n:Ast.Node.Index=.root;
var cand_ty:[]const u8="";
var cand_is_neg=false;var other_n:Ast.Node.Index=.root;if (isAsNonNegLit(&sem,fi.ast.then_expr)) |tl| {if (isNonNegLitNode(&tree,eu)) {cand_as_n=tl.as_node;cand_lit_n=tl.lit_node;cand_ty=tl.ty;other_n=eu;}} else if (isAsNonNegLit(&sem,else_n)) |el| {if (isNonNegLitNode(&tree,tu)) {cand_as_n=el.as_node;cand_lit_n=el.lit_node;cand_ty=el.ty;other_n=tu;}} else if (z162(&sem,fi.ast.then_expr)) |tneg| {if (isNonNegLitNode(&tree,eu) and !hasEnclosingReturn(&tree,sem.parents,ni)) {cand_as_n=tneg.as_node;cand_lit_n=tneg.lit_node;cand_ty=tneg.ty;cand_is_neg=true;other_n=eu;}} else if (z162(&sem,else_n)) |eneg| {if (isNonNegLitNode(&tree,tu) and !hasEnclosingReturn(&tree,sem.parents,ni)) {cand_as_n=eneg.as_node;cand_lit_n=eneg.lit_node;cand_ty=eneg.ty;cand_is_neg=true;other_n=tu;}}if (cand_as_n) |as_n| {if ((isAnyIntType(cand_ty) or isFloatType(cand_ty)) and fitsNonNegComptimeIntInType(&tree,cand_lit_n,cand_ty) and fitsNonNegComptimeIntInType(&tree,other_n,cand_ty)) {var if_anchored=false;if (!cand_is_neg) {if (z60(&sem,ni)) |sink| {if (sink.kind!=.outer_as_branch and isAnyIntType(sink.ty)) {
if (fitsNonNegComptimeIntInType(&tree,cand_lit_n,sink.ty) and fitsNonNegComptimeIntInType(&tree,other_n,sink.ty)) {if_anchored=true;}}}if (!if_anchored) {const outer_if=z247(&tree,sem.parents,ni);const p_if=sem.parents[outer_if];if (p_if!=0 and !peeled_nodes[p_if]) {var b_oas:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_oas,@enumFromInt(p_if))) |bc_oas| {
if (std.mem.eql(u8,bc_oas.name,"@as") and bc_oas.params.len==2 and @intFromEnum(bc_oas.params[1])==outer_if) {
const o_ty=sem.canonType(trimSrc(&tree,bc_oas.params[0]));if (isAnyIntType(o_ty) and fitsNonNegComptimeIntInType(&tree,cand_lit_n,o_ty) and fitsNonNegComptimeIntInType(&tree,other_n,o_ty)) {if_anchored=true;peeled_nodes[p_if]=true;}}}}}}if (if_anchored) {const sp_c=nodeSpan(&tree,as_n);try edits.append(a,.{ .start=sp_c.start,.end=sp_c.end,.replacement=trimSrc(&tree,cand_lit_n),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(as_n)]=true;peeled_else=true;n_peer_lit += 1;}}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {if (z60(&sem,ni)) |fsink| {if (fsink.kind!=.outer_as_branch and isFloatType(fsink.ty)) {const br_cand:?struct { as_n:Ast.Node.Index,inner_n:Ast.Node.Index }=blk_fc:{var b_f:[2]Ast.Node.Index=undefined;var b_fi:[2]Ast.Node.Index=undefined;if (isNonNegLitNode(&tree,tu)) {if (z283(&tree,&b_f,eu)) |bcf| {
if (std.mem.eql(u8,bcf.name,"@as") and bcf.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bcf.params[0])),fsink.ty)) {
const in_f=unwrapGrouped(&tree,bcf.params[1]);if (z283(&tree,&b_fi,in_f)) |bcfi| {
if ((std.mem.eql(u8,bcfi.name,"@floatFromInt") or std.mem.eql(u8,bcfi.name,"@floatCast")) and bcfi.params.len==1) {
break :blk_fc .{ .as_n=eu,.inner_n=in_f };}}}}} else if (isNonNegLitNode(&tree,eu)) {if (z283(&tree,&b_f,tu)) |bcf| {
if (std.mem.eql(u8,bcf.name,"@as") and bcf.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bcf.params[0])),fsink.ty)) {
const in_f=unwrapGrouped(&tree,bcf.params[1]);if (z283(&tree,&b_fi,in_f)) |bcfi| {
if ((std.mem.eql(u8,bcfi.name,"@floatFromInt") or std.mem.eql(u8,bcfi.name,"@floatCast")) and bcfi.params.len==1) {
break :blk_fc .{ .as_n=tu,.inner_n=in_f };}}}}}break :blk_fc null;};if (br_cand) |fc| {const sp_fc=nodeSpan(&tree,fc.as_n);try edits.append(a,.{ .start=sp_fc.start,.end=sp_fc.end,.replacement=try safeExprStr(a,&tree,fc.inner_n),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(fc.as_n)]=true;peeled_else=true;n_peer_lit += 1;}}if (!peeled_else and fsink.kind!=.outer_as_branch and isUnsignedIntAtLeast2(fsink.ty) and
tree.nodeTag(tu)==.sub_wrap and isNonNegLitNode(&tree,eu)){const sl_t,const sr_t=tree.nodeData(tu).node_and_node;const sru_t=unwrapGrouped(&tree,sr_t);if (isNonNegLitNode(&tree,sru_t)) {if (parseNonNegIntOrCharLit(trimSrc(&tree,sru_t))) |k_sub| {if (z113(&sem,sl_t)) |nl_t| {if (std.mem.eql(u8,nl_t.wide_ty,fsink.ty) and isUnsignedIntAtLeast2(nl_t.narrow_ty) and
fitsNonNegComptimeIntInType(&tree,eu,nl_t.narrow_ty)){if (z8(&sem,tu,nl_t.inner_node,nl_t.narrow_ty)) |bnds_t| {if (bnds_t.lo>=k_sub) {const sp_t=nodeSpan(&tree,nl_t.as_node);try edits.append(a,.{ .start=sp_t.start,.end=sp_t.end,.replacement=try safeExprStr(a,&tree,nl_t.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(nl_t.as_node)]=true;peeled_else=true;n_peer_lit += 1;}}}}}}}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {const outer_if_d1=z247(&tree,sem.parents,ni);const p_if_d1=sem.parents[outer_if_d1];const parent_is_dest_cast_d1=if (p_if_d1!=0) isDestInferredCastBuiltin(&tree,@enumFromInt(p_if_d1)) else false;if (!parent_is_dest_cast_d1) {if (z60(&sem,ni)) |usink_d1| {if (usink_d1.kind!=.outer_as_branch and isUnsignedIntAtLeast2(usink_d1.ty)) {const tr_cand_d1:?struct { as_n:Ast.Node.Index,inner_n:Ast.Node.Index }=blk_d1:{var b_as_d1:[2]Ast.Node.Index=undefined;var b_tr_d1:[2]Ast.Node.Index=undefined;if (isNonNegLitNode(&tree,eu) and fitsNonNegComptimeIntInType(&tree,eu,usink_d1.ty)) {if (z283(&tree,&b_as_d1,tu)) |bc_as_d1| {
if (std.mem.eql(u8,bc_as_d1.name,"@as") and bc_as_d1.params.len==2 and std.mem.eql(u8,sem.canonType(trimSrc(&tree,bc_as_d1.params[0])),usink_d1.ty)) {
const in_d1=unwrapGrouped(&tree,bc_as_d1.params[1]);if (z283(&tree,&b_tr_d1,in_d1)) |bc_tr_d1| {
if (std.mem.eql(u8,bc_tr_d1.name,"@truncate") and bc_tr_d1.params.len==1) {
break :blk_d1 .{ .as_n=tu,.inner_n=in_d1 };}}}}}break :blk_d1 null;};if (tr_cand_d1) |tc_d1| {const sp_d1=nodeSpan(&tree,tc_d1.as_n);try edits.append(a,.{ .start=sp_d1.start,.end=sp_d1.end,.replacement=try safeExprStr(a,&tree,tc_d1.inner_n),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(tc_d1.as_n)]=true;peeled_else=true;n_peer_lit += 1;}}}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {if (z60(&sem,ni)) |usink_c2| {if (usink_c2.kind!=.outer_as_branch and isUnsignedIntAtLeast2(usink_c2.ty)) {const cond_c2=unwrapGrouped(&tree,fi.ast.cond_expr);const ctag_c2=tree.nodeTag(cond_c2);if ((ctag_c2==.greater_or_equal or ctag_c2==.greater_than) and tree.nodeTag(tu)==.sub_wrap and tree.nodeTag(eu)==.sub_wrap) {const ca_raw,const cb_raw=tree.nodeData(cond_c2).node_and_node;const ca_u=unwrapGrouped(&tree,ca_raw);const cb_u=unwrapGrouped(&tree,cb_raw);if (tree.nodeTag(ca_u)==.identifier and tree.nodeTag(cb_u)==.identifier) {const a_name=tree.getNodeSource(ca_u);const b_name=tree.getNodeSource(cb_u);const tl_c2,const tr_c2=tree.nodeData(tu).node_and_node;const el_c2,const er_c2=tree.nodeData(eu).node_and_node;
if (z113(&sem,tl_c2)) |ntl| {if (z113(&sem,tr_c2)) |ntr| {if (z113(&sem,el_c2)) |nel| {if (z113(&sem,er_c2)) |ner| {if (std.mem.eql(u8,ntl.wide_ty,usink_c2.ty) and
std.mem.eql(u8,ntr.wide_ty,usink_c2.ty) and
std.mem.eql(u8,nel.wide_ty,usink_c2.ty) and
std.mem.eql(u8,ner.wide_ty,usink_c2.ty) and
std.mem.eql(u8,ntl.narrow_ty,ntr.narrow_ty) and
(std.mem.eql(u8,ntl.narrow_ty,"u8") or std.mem.eql(u8,ntl.narrow_ty,"u16")) and
tree.nodeTag(ntl.inner_node)==.identifier and std.mem.eql(u8,tree.getNodeSource(ntl.inner_node),a_name) and
tree.nodeTag(ntr.inner_node)==.identifier and std.mem.eql(u8,tree.getNodeSource(ntr.inner_node),b_name) and
tree.nodeTag(nel.inner_node)==.identifier and std.mem.eql(u8,tree.getNodeSource(nel.inner_node),b_name) and
tree.nodeTag(ner.inner_node)==.identifier and std.mem.eql(u8,tree.getNodeSource(ner.inner_node),a_name)){const sp1=nodeSpan(&tree,ntl.as_node);const sp2=nodeSpan(&tree,ntr.as_node);const sp3=nodeSpan(&tree,nel.as_node);const sp4=nodeSpan(&tree,ner.as_node);try edits.append(a,.{ .start=sp1.start,.end=sp1.end,.replacement=a_name,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp2.start,.end=sp2.end,.replacement=b_name,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp3.start,.end=sp3.end,.replacement=b_name,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });try edits.append(a,.{ .start=sp4.start,.end=sp4.end,.replacement=a_name,.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(ntl.as_node)]=true;peeled_nodes[@intFromEnum(ntr.as_node)]=true;peeled_nodes[@intFromEnum(nel.as_node)]=true;peeled_nodes[@intFromEnum(ner.as_node)]=true;peeled_else=true;n_peer_lit += 4;}}}}}}}}}}if (!peeled_else and !peeled_nodes[@intFromEnum(tu)] and !peeled_nodes[@intFromEnum(eu)]) {const outer_if=z247(&tree,sem.parents,ni);const p_if=sem.parents[outer_if];if (z113(&sem,fi.ast.then_expr)) |tn| {
if (!isAsBuiltinCallNode(&tree,eu)) {if (exactStaticType(&sem,eu,0)) |ety| {if (std.mem.eql(u8,ety,tn.wide_ty)) {const sp_t=nodeSpan(&tree,tn.as_node);try edits.append(a,.{ .start=sp_t.start,.end=sp_t.end,.replacement=try safeExprStr(a,&tree,tn.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(tn.as_node)]=true;peeled_else=true;n_peer_lit += 1;}}}} else if (z113(&sem,else_n)) |en| {if (!isAsBuiltinCallNode(&tree,tu)) {if (exactStaticType(&sem,tu,0)) |tty| {if (std.mem.eql(u8,tty,en.wide_ty)) {const sp_e=nodeSpan(&tree,en.as_node);try edits.append(a,.{ .start=sp_e.start,.end=sp_e.end,.replacement=try safeExprStr(a,&tree,en.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(en.as_node)]=true;peeled_else=true;n_peer_lit += 1;}}}if (!peeled_else and isNonNegLitNode(&tree,tu) and isUnsignedIntAtLeast2(en.narrow_ty) and fitsNonNegComptimeIntInType(&tree,tu,en.narrow_ty) and p_if!=0 and !peeled_nodes[p_if]) {var b_oas:[2]Ast.Node.Index=undefined;if (z283(&tree,&b_oas,@enumFromInt(p_if))) |bc_oas| {
if (std.mem.eql(u8,bc_oas.name,"@as") and bc_oas.params.len==2 and @intFromEnum(bc_oas.params[1])==outer_if) {
const o_ty=sem.canonType(trimSrc(&tree,bc_oas.params[0]));if (isUnsignedIntAtLeast2(o_ty) and isStrictValueSubtype(en.narrow_ty,o_ty)) {const sp_e=nodeSpan(&tree,en.as_node);try edits.append(a,.{ .start=sp_e.start,.end=sp_e.end,.replacement=try safeExprStr(a,&tree,en.inner_node),.rule_id=.FA6_peer_anchored_lit_and_narrow_cmp_peel });peeled_nodes[@intFromEnum(en.as_node)]=true;peeled_nodes[p_if]=true;peeled_else=true;n_peer_lit += 1;}}}}}}}}},else=>{},}}if (edits.items.len==0) return false;if (try renderAppliedSpanEdits(gpa,current.*,edits.items)) |cand_z| {const cand_audit=try audit.auditSource(gpa,cand_z);if ((!cur_audit.passesHardZeroGates() or cand_audit.passesHardZeroGates()) and cand_audit.paretoImproves(cur_audit.*,cand_z.len,current.*.len)) {gpa.free(current.*);current.*=cand_z;cur_audit.*=cand_audit;rstats.sites_applied[@intFromEnum(RuleId.FA6_peer_anchored_lit_and_narrow_cmp_peel)] += n_peer_lit + n_narrow_cmp;rstats.fa6_peer_lit_sites += n_peer_lit;rstats.fa6_narrow_cmp_sites += n_narrow_cmp;if (g_site_ledger) |led| {try led.fa6b_sites.appendSlice(led.alloc,local_fa6b.items);}return true;}gpa.free(cand_z);}return false;}
pub fn canonicalizeDocument(gpa:Allocator, src_in:[]const u8, mask:RuleMask, max_rounds:usize,) !struct {
source:[:0]u8, initial_audit:audit.AuditSummary, final_audit:audit.AuditSummary, stats:RuleStats, rounds:usize, } {
var current=try gpa.dupeSentinel(u8,src_in,0);
errdefer gpa.free(current);
const initial_audit=try audit.auditSource(gpa,current);
var cur_audit=initial_audit;
var stats=RuleStats{};
var rounds:usize=0;
while (rounds < max_rounds) :(rounds += 1) {
var changed=false;
if (try applyFrontierBLoopsPass(gpa,&current,&cur_audit,mask,&stats)) changed=true;
if (try applyBoolRoundtripPass(gpa,&current,&cur_audit,mask,&stats)) changed=true;
if (try applyExactSameTypeAsPass(gpa,&current,&cur_audit,mask,&stats)) changed=true;
if (try applyNestedDupAsPass(gpa,&current,&cur_audit,mask,&stats)) changed=true;
if (try applyVarDeclPromoteAndTypedSinkPass(gpa,&current,&cur_audit,mask,&stats)) changed=true;
if (try applyDestInferredCastAndShiftPass(gpa,&current,&cur_audit,mask,&stats)) changed=true;
if (try applyPeerAnchoredLitAndNarrowCmpPass(gpa,&current,&cur_audit,mask,&stats)) changed=true;
if (!changed) break;}
return .{
.source=current, .initial_audit=initial_audit, .final_audit=cur_audit, .stats=stats, .rounds=rounds,};}
fn runAssayerSelfTests(gpa: Allocator) !void {
const all_rules = RuleMask{};
const has_real_audit = (try audit.auditSource(gpa, "pub const _p = @as(u32, 1);\n")).totalHits() > 0; {
const p1 =
 \\pub fn probeUnsignedCmp(x: i32) bool {
 \\    return @as(u32, @bitCast(@as(i32, x))) > @as(u32, 3);
 \\}
;
const r = try canonicalizeDocument(gpa, p1, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@as(u32, @bitCast(x)) > 3") == null) return error.AssayerProbe1Failed; } {
const p2 =
 \\pub fn widenMul(x: u8) u32 {
 \\    const r: u32 = x * @as(u32, 2);
 \\    return r;
 \\}
;
const r = try canonicalizeDocument(gpa, p2, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "x * @as(u32, 2)") == null) return error.AssayerProbe2Failed; } {
const p3 =
 \\pub fn q15Mul(a: i16, b: i16) i32 {
 \\    const prod: i32 = @as(i32, a) * @as(i32, b) + @as(i32, 16384);
 \\    return prod;
 \\}
;
const r = try canonicalizeDocument(gpa, p3, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@as(i32, a) * @as(i32, b) + 16384") == null) return error.AssayerProbe3Failed; } {
const p4 =
 \\pub fn signedPtrOffset(arr: []const u32, idx: i32) u32 {
 \\    return arr[@as(usize, @bitCast(@as(isize, idx)))];
 \\}
;
const r = try canonicalizeDocument(gpa, p4, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@bitCast(@as(isize, idx))") == null) return error.AssayerProbe4Failed; } {
const p5 =
 \\pub const Buf = struct {
 \\    items: [16]usize = @splat(0),
 \\    len: usize = 0,
 \\    pub fn push(self: *Buf, v: usize) void {
 \\        self.items[self.len] = v;
 \\        self.len += 1;
 \\    }
 \\};
 \\pub fn growSum(b: *Buf) usize {
 \\    var i: usize = 0;
 \\    while (i < b.len) : (i += 1) {
 \\        if (b.items[i] < 4) b.push(b.items[i] + 1);
 \\    }
 \\    return b.len;
 \\}
;
const r = try canonicalizeDocument(gpa, p5, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "while (i < b.len)") == null) return error.AssayerProbe5Failed; } {
const p6 =
 \\pub fn varBoundMutatedViaPtr(start_v: usize) usize {
 \\    var lim: usize = 1;
 \\    const p: *usize = &lim;
 \\    var acc: usize = start_v;
 \\    var i: usize = 0;
 \\    while (i < lim) : (i += 1) {
 \\        acc += i + 1;
 \\        if (p.* < 4) p.* += 1;
 \\    }
 \\    return acc;
 \\}
;
const r = try canonicalizeDocument(gpa, p6, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "while (i < lim)") == null) return error.AssayerProbe6Failed; } {
const p7 =
 \\pub fn loOneRuntimeBound(arr: []u32, n: u32) void {
 \\    var i: u32 = 1;
 \\    while (i < n) : (i += 1) {
 \\        arr[i] = 0;
 \\    }
 \\}
;
const r = try canonicalizeDocument(gpa, p7, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "while (i < n)") == null) return error.AssayerProbe7Failed; } {
const p8 =
 \\pub fn narrowU32WrapHazard() u32 {
 \\    var acc: u32 = 0;
 \\    var i: u32 = 0;
 \\    while (i < 4) : (i += 1) {
 \\        acc +%= i *% 0x80000000;
 \\    }
 \\    return acc;
 \\}
;
const r = try canonicalizeDocument(gpa, p8, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "while (i < 4)") == null) return error.AssayerProbe8Failed; } {
const p9 =
 \\pub fn p1NarrowCounterUsizeBound(arr: []u8, n: usize) u32 {
 \\    var steps: u32 = 0;
 \\    var i: u4 = 0;
 \\    while (i < n) : (i +%= 1) {
 \\        steps += arr[i];
 \\        if (steps > 40) break;
 \\    }
 \\    return steps;
 \\}
;
const r = try canonicalizeDocument(gpa, p9, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "while (i < n)") == null) return error.AssayerV51ProbeP1Failed; } {
const p10 =
 \\pub fn p2Fa6bCmpOnly(a: u8, b: u8) u32 {
 \\    const cmp: bool = @as(u32, a) < @as(u32, b);
 \\    const sum: u32 = @as(u32, a) + @as(u32, b);
 \\    return if (cmp) sum else sum + 1;
 \\}
;
const r = try canonicalizeDocument(gpa, p10, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const cmp: bool = a < b;") == null) return error.AssayerV51ProbeP2CmpFailed;
if (std.mem.indexOf(u8, r.source, "@as(u32, a) + @as(u32, b)") == null) return error.AssayerV51ProbeP2AddFailed; } {
const p11 =
 \\pub fn p3Fa1SliceParent() u8 {
 \\    var arr: [4]u8 = .{ 1, 2, 3, 4 };
 \\    const s = @as([4]u8, arr)[0..2];
 \\    arr[0] = 9;
 \\    return s[0];
 \\}
;
const r = try canonicalizeDocument(gpa, p11, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@as([4]u8, arr)[0..2]") == null) return error.AssayerV51ProbeP3Failed; } {
const p12 =
 \\pub const S = struct { x: u8 };
 \\pub fn p4Fa1FieldAddrParent() u8 {
 \\    var s = S{ .x = 1 };
 \\    const p = &@as(S, s).x;
 \\    s.x = 9;
 \\    return p.*;
 \\}
;
const r = try canonicalizeDocument(gpa, p12, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "&@as(S, s).x") == null) return error.AssayerV51ProbeP4Failed; } {
const p13 =
 \\pub const S2 = struct {
 \\    x: u8,
 \\    pub fn get(self: *const S2, mut_s: *S2) u8 {
 \\        mut_s.x = 7;
 \\        return self.x;
 \\    }
 \\};
 \\pub fn p5Fa1MethodReceiver() u8 {
 \\    var s = S2{ .x = 1 };
 \\    return @as(S2, s).get(&s);
 \\}
;
const r = try canonicalizeDocument(gpa, p13, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@as(S2, s).get(&s)") == null) return error.AssayerV51ProbeP5Failed; } {
const p14 =
 \\pub fn p6Fa7UnsignedVsSignedBridge(b_u8: u8, s_i8: i8) u32 {
 \\    if (@as(u32, @bitCast(@as(i32, b_u8))) < 0x80) {
 \\        return @as(u32, @bitCast(@as(i32, s_i8)));
 \\    }
 \\    return 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p14, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "if (b_u8 < 0x80)") == null) return error.AssayerV52ProbeP6UnsignedFailed;
if (std.mem.indexOf(u8, r.source, "@bitCast(@as(i32, s_i8))") == null) return error.AssayerV52ProbeP6SignedPreservedFailed; } {
const p15 =
 \\pub fn p7Fa8BareLitRangeGuard(b_u8: u8) bool {
 \\    const ok_in_range: bool = @as(u32, b_u8) < 200;
 \\    const out_of_range: bool = @as(u32, b_u8) < 300;
 \\    return ok_in_range and out_of_range;
 \\}
;
const r = try canonicalizeDocument(gpa, p15, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const ok_in_range: bool = b_u8 < 200;") == null) return error.AssayerV52ProbeP7InRangeFailed;
if (std.mem.indexOf(u8, r.source, "@as(u32, b_u8) < 300") == null) return error.AssayerV52ProbeP7OutRangeFailed; } {
const p16 =
 \\pub fn p8Fa9SameTypeTruncate(x: u32) i32 {
 \\    const narrow: u16 = @as(u16, @truncate(x));
 \\    return @bitCast(@as(u32, @truncate(x)) + @as(u32, narrow));
 \\}
;
const r = try canonicalizeDocument(gpa, p16, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@truncate(x)) +") != null) return error.AssayerV52ProbeP8SameTypeTruncFailed; } {
const p17 =
 \\pub fn p9NegationSinkGuard(u: u32) i32 {
 \\    const c: f64 = -@as(f64, 0.5);
 \\    if (c < 0.0) return -@as(i32, @bitCast(u));
 \\    return (-@as(i32, 1));
 \\}
;
const r = try canonicalizeDocument(gpa, p17, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const c: f64 = -0.5;") == null) return error.AssayerV52ProbeP9FloatLitFailed;
if (std.mem.indexOf(u8, r.source, "-@as(i32, @bitCast(u))") == null) return error.AssayerV52ProbeP9BitCastGuardFailed;
if (std.mem.indexOf(u8, r.source, "-@as(i32, 1)") == null) return error.AssayerV52ProbeP9N09GuardFailed; } {
const p18 =
 \\pub fn p10SignedLiteralSubscriptLoop(arr: *[4]u8, n: i32) u8 {
 \\    var i: i32 = undefined;
 \\    {
 \\        i = 0;
 \\        while (i < 4) : (i += 1) {
 \\            arr.*[@bitCast(@as(isize, @intCast(i)))] +%= 1;
 \\        }
 \\    }
 \\    var k: i32 = 0;
 \\    while (k < n) : (k += 1) {
 \\        arr.*[@intCast(k)] +%= 1;
 \\    }
 \\    return arr.*[0];
 \\}
;
const r = try canonicalizeDocument(gpa, p18, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "for (0..4) |i|") == null) return error.AssayerV52ProbeP10LitLoopFailed;
if (std.mem.indexOf(u8, r.source, "arr.*[i] +%= 1;") == null) return error.AssayerV52ProbeP10SubscriptPeelFailed;
if (std.mem.indexOf(u8, r.source, "while (k < n)") == null) return error.AssayerV52ProbeP10RuntimeSignedGuardFailed; } {
const p19 =
 \\pub fn p11Fa10NarrowBitwiseGuards(x: u8) u8 {
 \\    const xt: u8 = @bitCast(@as(i8, @truncate((@as(i32, x) << 1) ^ (((@as(i32, x) >> 7) & 1) * 0x1b))));
 \\    const ovf: u8 = @bitCast(@as(i8, @truncate(@as(i32, x) + 1)));
 \\    const hi_shr: u8 = @bitCast(@as(i8, @truncate((@as(i32, x) << 1) >> 2)));
 \\    return xt ^ ovf ^ hi_shr;
 \\}
;
const r = try canonicalizeDocument(gpa, p19, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const xt: u8 = (x << 1) ^ (((x >> 7) & 1) * 0x1b);") == null) return error.AssayerV53ProbeP11XtimeLowerFailed;
if (std.mem.indexOf(u8, r.source, "@truncate(@as(i32, x) + 1)") == null) return error.AssayerV53ProbeP11AddOverflowGuardFailed;
if (std.mem.indexOf(u8, r.source, "@truncate((@as(i32, x) << 1) >> 2)") == null) return error.AssayerV53ProbeP11HighBitShrGuardFailed; } {
const p20 =
 \\pub const tab: [2]f32 = [2]f32{
 \\    @floatCast(-@as(f64, 0.0703125)),
 \\    @floatCast(@as(f64, 0.56418961287)),
 \\};
 \\pub fn p12Fa11FloatCastLit(d: f64) f32 {
 \\    const c: f32 = @floatCast(-@as(f64, 0.0703125));
 \\    return c + @as(f32, @floatCast(d));
 \\}
;
const r = try canonicalizeDocument(gpa, p20, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const c: f32 = -0.0703125;") == null) return error.AssayerV53ProbeP12ConstFailed;
if (std.mem.indexOf(u8, r.source, "0.56418961287") == null or std.mem.indexOf(u8, r.source, "@floatCast(@as(f64, 0.56418961287))") != null) return error.AssayerV53ProbeP12ArrayInitFailed;
if (std.mem.indexOf(u8, r.source, "@floatCast(d)") == null) return error.AssayerV53ProbeP12RuntimeGuardFailed; } {
const p21 =
 \\pub fn p13Fa11FloatFromIntGuards(x: f32) f32 {
 \\    const neg1: f32 = @floatFromInt(-@as(i32, 1));
 \\    const big: f32 = @floatFromInt(@as(i32, 16777217));
 \\    if (x == 0.0) return @as(f32, @floatFromInt(-@as(i32, 1))) / 0.0;
 \\    return neg1 + big;
 \\}
;
const r = try canonicalizeDocument(gpa, p21, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const neg1: f32 = -1;") == null) return error.AssayerV53ProbeP13NegOnePeelFailed;
if (std.mem.indexOf(u8, r.source, "16777217)") == null) return error.AssayerV53ProbeP13PrecisionGuardFailed;
if (std.mem.indexOf(u8, r.source, "@floatFromInt(-@as(i32, 1))") == null) return error.AssayerV53ProbeP13N09GuardFailed; } {
const p22 =
 \\pub fn p14UsizeIsizePtrOffset(p: [*]const u8, s_i32: i32) [*]const u8 {
 \\    const q = p + @as(usize, @bitCast(@as(isize, @intCast(@as(i32, 3)))));
 \\    return q + @as(usize, @bitCast(@as(isize, @intCast(s_i32))));
 \\}
;
const r = try canonicalizeDocument(gpa, p22, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const q = p + 3;") == null) return error.AssayerV53ProbeP14LitPtrOffsetFailed;
if (std.mem.indexOf(u8, r.source, "@bitCast(@as(isize, s_i32))") == null and std.mem.indexOf(u8, r.source, "@intCast(s_i32)") == null) return error.AssayerV53ProbeP14SignedGuardFailed; } {
const p23 =
 \\pub const state_t = [4][4]u8;
 \\pub fn p15NestedC89Loop(state: *state_t) u8 {
 \\    var j: u8 = undefined;
 \\    for (0..4) |i| {
 \\        {
 \\            j = 0;
 \\            while (j < 4) : (j +%= 1) {
 \\                state.*[j][i] = 0;
 \\            }
 \\        }
 \\    }
 \\    var k: u8 = undefined;
 \\    for (0..4) |i| {
 \\        {
 \\            k = 0;
 \\            while (k < 4) : (k +%= 1) {
 \\                state.*[k][i] +%= 1;
 \\            }
 \\        }
 \\    }
 \\    return k;
 \\}
;
const r = try canonicalizeDocument(gpa, p23, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "for (0..4) |j|") == null) return error.AssayerV53ProbeP15NestedLiftFailed;
if (std.mem.indexOf(u8, r.source, "var j: u8 = undefined;") != null) return error.AssayerV53ProbeP15DeclDeleteFailed;
if (std.mem.indexOf(u8, r.source, "while (k < 4)") == null) return error.AssayerV53ProbeP15PostLoopReadGuardFailed; } {
const p24 =
 \\pub fn p16NestedPtrCastCollapse(dst: ?*anyopaque, buf: *[16]u32) void {
 \\    const p1: [*]u8 = @ptrCast(@alignCast(@as(?*anyopaque, @ptrCast(@alignCast(buf)))));
 \\    const p2: [*]u16 = @ptrCast(@alignCast(@as([*]u64, @ptrCast(@alignCast(dst)))));
 \\    p1[0] = @truncate(p2[0]);
 \\}
;
const r = try canonicalizeDocument(gpa, p24, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const p1: [*]u8 = @ptrCast(@alignCast(buf));") == null) return error.AssayerV54ProbeP16CollapseFailed;
if (std.mem.indexOf(u8, r.source, "@as([*]u64, @ptrCast(@alignCast(dst)))") == null) return error.AssayerV54ProbeP16AlignGuardFailed; } {
const p25 =
 \\pub fn p17ShiftAndBitwiseLitGuards(x: u32, k: u32) u64 {
 \\    const h: u32 = @as(u32, 0xC103) ^ @as(u32, 0x811C9DC5);
 \\    const mask48: u64 = (@as(u64, 1) << 48) -% 1;
 \\    const const_sh: u32 = x | (@as(u32, 1) << 16);
 \\    const rt_sh: u32 = x | (@as(u32, 1) << @intCast(k));
 \\    const not_sh: u32 = ~(@as(u32, 1) << 16);
 \\    return mask48 ^ @as(u64, h ^ const_sh ^ rt_sh ^ not_sh);
 \\}
;
const r = try canonicalizeDocument(gpa, p25, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const h: u32 = 0xC103 ^ 0x811C9DC5;") == null) return error.AssayerV54ProbeP17XorLitFailed;
if (std.mem.indexOf(u8, r.source, "const mask48: u64 = (@as(u64, 1) << 48) -% 1;") == null) return error.AssayerV54ProbeP17Mask48Failed;
if (std.mem.indexOf(u8, r.source, "const const_sh: u32 = x | (1 << 16);") == null) return error.AssayerV54ProbeP17ConstShiftFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, 1) << @intCast(k))") == null) return error.AssayerV54ProbeP17RuntimeRhsGuardFailed;
if (std.mem.indexOf(u8, r.source, "~(@as(u32, 1) << 16)") == null) return error.AssayerV54ProbeP17BitNotGuardFailed; } {
const p26 =
 \\pub fn p18IntCastInnerAsPeel(x: u32, b_u8: u8, s_i8: i8) u32 {
 \\    const a: u32 = x << @intCast(@as(u32, b_u8));
 \\    const b: u32 = x >> @intCast(@as(u32, @bitCast(@as(i32, b_u8))));
 \\    const c: u32 = x >> @intCast(@as(u32, @bitCast(@as(i32, s_i8))));
 \\    return a ^ b ^ c;
 \\}
;
const r = try canonicalizeDocument(gpa, p26, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "x << @intCast(b_u8)") == null) return error.AssayerV54ProbeP18DirectPeelFailed;
if (std.mem.indexOf(u8, r.source, "x >> @intCast(b_u8)") == null) return error.AssayerV54ProbeP18BridgePeelFailed;
if (std.mem.indexOf(u8, r.source, "@bitCast(@as(i32, s_i8))") == null) return error.AssayerV54ProbeP18SignedGuardFailed; } {
const p27 =
 \\pub fn p19MaskedNarrowCmp(b0: u8) bool {
 \\    const ok_mask: bool = (@as(i32, b0) & 0xe0) == 0xc0;
 \\    const bad_shl: bool = (@as(i32, b0) << 1) == 0x100;
 \\    return ok_mask and !bad_shl;
 \\}
;
const r = try canonicalizeDocument(gpa, p27, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const ok_mask: bool = (b0 & 0xe0) == 0xc0;") == null) return error.AssayerV54ProbeP19MaskCmpFailed;
if (std.mem.indexOf(u8, r.source, "(@as(i32, b0) << 1) == 0x100") == null) return error.AssayerV54ProbeP19HighBitGuardFailed; } {
const p28 =
 \\pub fn p20IfLitAndSignedNegCmp(n_i32: i32, c: bool) usize {
 \\    const ok_neg: bool = @as(i64, n_i32) < -@as(i64, 1022);
 \\    const wide_neg: bool = @as(i64, n_i32) < -@as(i64, 5000000000);
 \\    const step: usize = if (c) @as(u32, 4) else 0;
 \\    const hdr: usize = 2 +% (if (c) @as(usize, 4) else 0);
 \\    return if (ok_neg and !wide_neg) step + hdr else 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p28, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const ok_neg: bool = n_i32 < -1022;") == null) return error.AssayerV54ProbeP20SignedNegCmpFailed;
if (std.mem.indexOf(u8, r.source, "5000000000") == null or std.mem.indexOf(u8, r.source, "@as(i64, n_i32) < -5000000000") == null) return error.AssayerV54ProbeP20WideRangeGuardFailed;
if (std.mem.indexOf(u8, r.source, "const step: usize = if (c) 4 else 0;") == null) return error.AssayerV54ProbeP20DirectIfSinkFailed;
if (std.mem.indexOf(u8, r.source, "if (c) @as(usize, 4) else 0") == null) return error.AssayerV54ProbeP20BinOpIfGuardFailed; } {
const p29 =
 \\pub fn p21PeerAnchoredWidening(pos_u32: u32, len_usize: usize, h_u32: u32, buf_u8: [*]const u8) u32 {
 \\    const ok_cmp: bool = @as(usize, pos_u32) < len_usize;
 \\    const h_next: u32 = (h_u32 ^ @as(u32, buf_u8[0])) *% 0x01000193;
 \\    const both_narrow: u32 = @as(u32, buf_u8[0]) + @as(u32, buf_u8[1]);
 \\    const shl_pair: u32 = (@as(u32, buf_u8[0]) << 8) | @as(u32, buf_u8[1]);
 \\    return if (ok_cmp) h_next ^ both_narrow ^ shl_pair else 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p29, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const ok_cmp: bool = pos_u32 < len_usize;") == null) return error.AssayerV55ProbeP21CmpPeelFailed;
if (std.mem.indexOf(u8, r.source, "(h_u32 ^ buf_u8[0]) *% 0x01000193") == null) return error.AssayerV55ProbeP21BinSubPeelFailed;
if (std.mem.indexOf(u8, r.source, "@as(u32, buf_u8[0]) + @as(u32, buf_u8[1])") == null) return error.AssayerV55ProbeP21BothNarrowGuardFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, buf_u8[0]) << 8) | buf_u8[1]") == null) return error.AssayerV55ProbeP21ShlGuardFailed; } {
const p30 =
 \\pub fn p22NarrowUnsignedBitwiseAndShr(b_u8: u8, entry_u16: u16) u32 {
 \\    const lo: u32 = @as(u32, b_u8) & 15;
 \\    const nb: u32 = (@as(u32, entry_u16) >> 8) & 15;
 \\    const b0: u8 = @truncate((@as(u32, entry_u16) >> 8) | 0x80);
 \\    const hi_xor: u32 = @as(u32, b_u8) ^ 0xC103;
 \\    const shl_keep: u32 = (@as(u32, b_u8) << 4) & 0xFF;
 \\    const mul_keep: u32 = (@as(u32, b_u8) ^ 0x5C) *% 0x01000193;
 \\    return lo ^ nb ^ @as(u32, b0) ^ hi_xor ^ shl_keep ^ mul_keep;
 \\}
;
const r = try canonicalizeDocument(gpa, p30, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const lo: u32 = b_u8 & 15;") == null) return error.AssayerV55ProbeP22BitAndFailed;
if (std.mem.indexOf(u8, r.source, "const nb: u32 = (entry_u16 >> 8) & 15;") == null) return error.AssayerV55ProbeP22ShrMaskFailed;
if (std.mem.indexOf(u8, r.source, "const b0: u8 = @truncate((entry_u16 >> 8) | 0x80);") == null) return error.AssayerV55ProbeP22TruncShrFailed;
if (std.mem.indexOf(u8, r.source, "@as(u32, b_u8) ^ 0xC103") == null) return error.AssayerV55ProbeP22WideXorGuardFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, b_u8) << 4) & 0xFF") == null) return error.AssayerV55ProbeP22ShlGuardFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, b_u8) ^ 0x5C) *% 0x01000193") == null) return error.AssayerV55ProbeP22WideMulGuardFailed; } {
const p31 =
 \\pub fn p23OneByteAlignedPtrCast(words4: *[4]u32) u32 {
 \\    var iv16: [16]u8 = @splat(0);
 \\    const p_u8: [*]u8 = @ptrCast(@alignCast(&iv16));
 \\    const p_u32: [*]u32 = @ptrCast(@alignCast(&iv16));
 \\    const p_from_u32: [*]u8 = @ptrCast(@alignCast(words4));
 \\    return @as(u32, p_u8[0]) ^ p_u32[0] ^ @as(u32, p_from_u32[0]);
 \\}
;
const r = try canonicalizeDocument(gpa, p31, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const p_u8: [*]u8 = @ptrCast(&iv16);") == null) return error.AssayerV55ProbeP23PeelFailed;
if (std.mem.indexOf(u8, r.source, "const p_u32: [*]u32 = @ptrCast(@alignCast(&iv16));") == null) return error.AssayerV55ProbeP23DestAlignGuardFailed;
if (std.mem.indexOf(u8, r.source, "const p_from_u32: [*]u8 = @ptrCast(@alignCast(words4));") == null) return error.AssayerV55ProbeP23SrcAlignGuardFailed; } {
const p32 =
 \\pub fn p24LitIntCastAndMaskedTruncate(v_u32: u32) u32 {
 \\    const a_uz: usize = @intCast(@as(i32, 2));
 \\    const sh_c: u32 = (@as(u32, 1) << @intCast(@as(i32, 7) - 1)) -% 1;
 \\    const masked_ok: u32 = @as(u16, @truncate((v_u32 +% 1) & 0x3FFF));
 \\    const masked_wide: u32 = @as(u16, @truncate((v_u32 +% 1) & 0x1FFFF));
 \\    return @as(u32, @truncate(a_uz)) ^ sh_c ^ masked_ok ^ masked_wide;
 \\}
;
const r = try canonicalizeDocument(gpa, p32, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const a_uz: usize = 2;") == null) return error.AssayerV55ProbeP24LitIntCastFailed;
if (std.mem.indexOf(u8, r.source, "const sh_c: u32 = (@as(u32, 1) << (7 - 1)) -% 1;") == null) return error.AssayerV55ProbeP24ShiftExprFailed;
if (std.mem.indexOf(u8, r.source, "const masked_ok: u32 = ((v_u32 +% 1) & 0x3FFF);") == null) return error.AssayerV55ProbeP24MaskedTruncFailed;
if (std.mem.indexOf(u8, r.source, "@as(u16, @truncate((v_u32 +% 1) & 0x1FFFF))") == null) return error.AssayerV55ProbeP24WideMaskGuardFailed; } {
const p33 =
 \\pub const S = struct { v: u8 };
 \\pub fn p25AssayerMinMaxPeerHazards(arr: *[4]u8, p: *const S, p16: *const u16, a_u8: u8, b_u32: u32, c_u16: u16) u32 {
 \\    const s2b: u32 = @as(u32, arr[0]) + @min(b_u32, 255);
 \\    const s2c: u32 = @as(u32, p.v) + @min(a_u8, b_u32);
 \\    const s9: u32 = @as(u32, p16.*) + @min(c_u16, b_u32);
 \\    const s16: u32 = (@as(u32, a_u8) | 0x80) + @min(a_u8, b_u32);
 \\    const s2d: u32 = @as(u32, arr[0]) + @min(b_u32, c_u16, a_u8);
 \\    const s2e: u32 = @as(u32, arr[0]) + @max(a_u8, 300);
 \\    return s2b ^ s2c ^ s9 ^ s16 ^ s2d ^ s2e;
 \\}
;
const r = try canonicalizeDocument(gpa, p33, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@as(u32, arr[0]) + @min(b_u32, 255)") == null) return error.AssayerV55ProbeS2bMinLitFailed;
if (std.mem.indexOf(u8, r.source, "@as(u32, p.v) + @min(a_u8, b_u32)") == null) return error.AssayerV55ProbeS2cMinU8U32Failed;
if (std.mem.indexOf(u8, r.source, "@as(u32, p16.*) + @min(c_u16, b_u32)") == null) return error.AssayerV55ProbeS9MinU16U32Failed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, a_u8) | 0x80) + @min(a_u8, b_u32)") == null) return error.AssayerV55ProbeS16Fa16bMinU8U32Failed;
if (std.mem.indexOf(u8, r.source, "@as(u32, arr[0]) + @min(b_u32, c_u16, a_u8)") == null) return error.AssayerV55ProbeS2dMin3ArgsFailed;
if (std.mem.indexOf(u8, r.source, "@as(u32, arr[0]) + @max(a_u8, 300)") == null) return error.AssayerV55ProbeS2eMaxLit300Failed; } {
const p34 =
 \\pub const CanFilterBits = packed struct(u32) { std_id: u11 = 0, pad: u21 = 0 };
 \\pub fn p26PackedAndForSliceWidening(flt: *const CanFilterBits, buf: []const u8, eff_mask: u32, hi_w: u32, lo_w: u32) u64 {
 \\    const hit: bool = (eff_mask == (@as(u32, flt.std_id) & eff_mask));
 \\    var bx: u32 = if (hit) 1 else 0;
 \\    for (buf) |b| {
 \\        bx = (bx << 3) ^ @as(u32, b);
 \\    }
 \\    const su: u16 = 0x0020;
 \\    const xored: u32 = 0x00000180 ^ @as(u32, su);
 \\    const sc: u64 = @as(u32, su) & 0x03FF;
 \\    const packed64: u64 = (@as(u64, hi_w) << 32) | @as(u64, lo_w);
 \\    return sc ^ packed64 ^ @as(u64, bx ^ xored);
 \\}
;
const r = try canonicalizeDocument(gpa, p34, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "flt.std_id & eff_mask") == null) return error.AssayerV56ProbeP26BitfieldPeelFailed;
if (std.mem.indexOf(u8, r.source, "(bx << 3) ^ b;") == null) return error.AssayerV56ProbeP26ForSliceCaptureFailed;
if (std.mem.indexOf(u8, r.source, "const xored: u32 = 0x00000180 ^ su;") == null) return error.AssayerV56ProbeP26SymmetricBitopFailed;
if (std.mem.indexOf(u8, r.source, "const sc: u64 = su & 0x03FF;") == null) return error.AssayerV56ProbeP26WiderSinkBitopFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u64, hi_w) << 32) | lo_w;") == null) return error.AssayerV56ProbeP26ShlPeerIdentFailed; } {
const p35 =
 \\pub fn c2zMemcmp(a: ?*const anyopaque, b: ?*const anyopaque, n: usize) i32 {
 \\    _ = a; _ = b; _ = n; return 0;
 \\}
 \\pub fn p27PtrAlignConstCast(path: [*:0]const u8, len: usize, key: ?*const anyopaque) i32 {
 \\    const d: [*]u8 = @ptrCast(@alignCast(@constCast(key)));
 \\    const r = c2zMemcmp(@ptrCast(@alignCast(path + (len -% 4))), @ptrCast(@alignCast(@constCast("Accept"))), 6);
 \\    return r + @as(i32, d[0]);
 \\}
;
const r = try canonicalizeDocument(gpa, p35, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const d: [*]u8 = @ptrCast(@constCast(key));") == null) return error.AssayerV56ProbeP27MutConstCastKeepFailed;
if (std.mem.indexOf(u8, r.source, "@ptrCast(path + (len -% 4))") == null) return error.AssayerV56ProbeP27PtrOffsetAlignPeelFailed;
if (std.mem.indexOf(u8, r.source, ", \"Accept\", 6);") == null) return error.AssayerV56ProbeP27ConstSinkConstCastPeelFailed; } {
const p36 =
 \\pub fn p28ModularTruncateAndConstSub(x: u64, c: u8) u8 {
 \\    const oct: u8 = @truncate(0x30 +% @as(u32, @truncate(x & 7)));
 \\    const fold: i32 = @as(i32, c) + (@as(i32, 'a') - 'A');
 \\    return oct ^ @as(u8, @truncate(@as(u32, @bitCast(fold))));
 \\}
;
const r = try canonicalizeDocument(gpa, p36, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const oct: u8 = @truncate(0x30 +% (x & 7));") == null) return error.AssayerV56ProbeP28ModularTruncFailed;
if (std.mem.indexOf(u8, r.source, "(@as(i32, c) + ('a' - 'A'))") == null and std.mem.indexOf(u8, r.source, "@as(i32, c) + ('a' - 'A')") == null) return error.AssayerV56ProbeP28ConstSubFailed; } {
const p37 =
 \\pub fn p29UnionFieldAndUsizeU64Peer(x: f64, bb_v: u32, n_ops: usize, buf: [*]const u8) u32 {
 \\    const union_u = packed union { f: f64, i: u64 };
 \\    const u: union_u = union_u{ .f = x };
 \\    const e: u32 = @truncate((u.i >> 52) & @as(u64, 0x7ff));
 \\    const vis: u32 = @truncate((@as(u64, bb_v) +% n_ops) & @as(u64, 0x3FFFF));
 \\    const al: u32 = @truncate(@as(usize, @intCast(@intFromPtr(buf))) & 7);
 \\    return e ^ vis ^ al;
 \\}
;
const r = try canonicalizeDocument(gpa, p37, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "(u.i >> 52) & 0x7ff") == null) return error.AssayerV57ProbeP29UnionFieldPeelFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u64, bb_v) +% n_ops) & 0x3FFFF") == null) return error.AssayerV57ProbeP29UsizeU64PeerFailed;
if (std.mem.indexOf(u8, r.source, "@truncate(@intFromPtr(buf) & 7)") == null) return error.AssayerV57ProbeP29IntFromPtrFailed; } {
const p38 =
 \\pub fn c2zSprintf(dst: ?*anyopaque, fmt: [*:0]const u8, a0: anytype) i32 {
 \\    _ = dst; _ = fmt; _ = a0; return 0;
 \\}
 \\pub fn p30ConstCastStringLitSinks(flags: u32, x: [*]u8, ii: i32) i32 {
 \\    const fstr: [*]const u8 = if ((flags & 1) != 0) @constCast("|TIMER_ABSTIME") else @constCast("|0");
 \\    const mstr: [*]u8 = @constCast("mutable_sink");
 \\    const n = c2zSprintf(x, if (ii == 0) @constCast("%.2X") else @constCast(":%.2X"), fstr[0] ^ mstr[0]);
 \\    return n;
 \\}
;
const r = try canonicalizeDocument(gpa, p38, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const fstr: [*]const u8 = if ((flags & 1) != 0) \"|TIMER_ABSTIME\" else \"|0\";") == null) return error.AssayerV57ProbeP30ConstVarDeclFailed;
if (std.mem.indexOf(u8, r.source, "const mstr: [*]u8 = @constCast(\"mutable_sink\");") == null) return error.AssayerV57ProbeP30MutGuardFailed;
if (std.mem.indexOf(u8, r.source, "if (ii == 0) \"%.2X\" else \":%.2X\"") == null) return error.AssayerV57ProbeP30AnytypeCallSinkFailed; } {
const p39 =
 \\pub fn p31OptPtrNullAndReadOnlyConstCast(p: ?*const anyopaque, h: [*]const u8, os: usize) ?[*:0]const u8 {
 \\    if (p == @as(?*anyopaque, null)) return null;
 \\    if (@as([*]u8, @ptrCast(@constCast(p)))[os] != 0) {
 \\        return @ptrCast(@as([*]u8, @ptrCast(@constCast(p))) + os);
 \\    }
 \\    const q: ?[*]const u8 = if (os > 0) h - 2 else @as(?[*]const u8, null);
 \\    return @ptrCast(q);
 \\}
;
const r = try canonicalizeDocument(gpa, p39, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "if (p == null)") == null) return error.AssayerV57ProbeP31EqNullFailed;
if (std.mem.indexOf(u8, r.source, "@as([*]const u8, @ptrCast(p))[os] != 0") == null) return error.AssayerV57ProbeP31ReadOnlyIdxFailed;
if (std.mem.indexOf(u8, r.source, "return @ptrCast(@as([*]const u8, @ptrCast(p)) + os);") == null) return error.AssayerV57ProbeP31ConstRetAddFailed;
if (std.mem.indexOf(u8, r.source, "else null;") == null) return error.AssayerV57ProbeP31IfElseNullFailed; } {
const p40 =
 \\pub fn p32NestedAsAndDivTruncAndConstExpr(cur_items: u16, n_tags: usize, k: i32, e: i32) i32 {
 \\    const dec: u16 = @truncate(@as(u32, @bitCast(@as(i32, cur_items) + @as(i32, @as(u16, @truncate(n_tags))))) & 0xFFFF);
 \\    const q: i32 = @divTrunc(k, @as(i32, 2));
 \\    const lim_ok: bool = e >= (((@as(i32, 0x7ff) - 0x3ff) - 52) - 1);
 \\    return if (lim_ok) @as(i32, dec) + q else 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p40, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "(@as(u32, cur_items) + @as(u16, @truncate(n_tags)))") == null) return error.AssayerV57ProbeP32NestedAsFailed;
if (std.mem.indexOf(u8, r.source, "@divTrunc(k, 2)") == null) return error.AssayerV57ProbeP32DivTruncFailed;
if (std.mem.indexOf(u8, r.source, "(((0x7ff - 0x3ff) - 52) - 1)") == null) return error.AssayerV57ProbeP32NestedConstExprFailed; } {
const p41 =
 \\pub fn probe33(x: u64, d: i32) u64 {
 \\    return x << @intCast(@as(usize, @bitCast(@as(isize, 64 - d))));
 \\}
;
const r = try canonicalizeDocument(gpa, p41, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "return x << @intCast(64 - d);") == null) return error.AssayerV58ProbeP33ShiftRhsPeelFailed; } {
const p42 =
 \\pub fn probe34(rhi: usize, zhi: usize, rlo: usize, zlo: usize) usize {
 \\    var acc: usize = rhi;
 \\    acc +%= zhi +% @as(usize, @intFromBool((rlo < zlo)));
 \\    return acc;
 \\}
;
const r = try canonicalizeDocument(gpa, p42, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "acc +%= zhi +% @intFromBool((rlo < zlo));") == null) return error.AssayerV58ProbeP34IntFromBoolPeerPeelFailed; } {
const p43 =
 \\pub fn probe35(uxi_in: u64, ex: i32) u64 {
 \\    var uxi: u64 = uxi_in;
 \\    uxi |= @as(usize, @bitCast(@as(isize, ex))) << 52;
 \\    return uxi;
 \\}
;
const r = try canonicalizeDocument(gpa, p43, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "uxi |= @as(u64, @bitCast(@as(i64, ex))) << 52;") == null) return error.AssayerV58ProbeP35Ilp32ShiftUpgradeFailed; } {
const p44 =
 \\pub fn probe36a(val: i32) i16 {
 \\    if (val < -32768) return @truncate(-@as(i32, 32768));
 \\    return @truncate(-@as(i32, 1));
 \\}
;
const r = try canonicalizeDocument(gpa, p44, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "if (val < -32768) return -32768;") == null) return error.AssayerV58ProbeP36SignedTruncatePeelFailed;
if (std.mem.indexOf(u8, r.source, "return @truncate(-@as(i32, 1));") == null) return error.AssayerV58ProbeP36N09GuardFailed; } {
const p45 =
 \\const Tbl = struct {
 \\    const p: [4]f64 = .{ 1.0, 2.0, 3.0, 4.0 };
 \\};
 \\pub fn takeMany(ptr: [*]const f64, s: [*]const u8) [*]const u8 {
 \\    _ = ptr;
 \\    return @ptrCast(s);
 \\}
 \\pub fn probe37(s: [*]const u8) [*]const u8 {
 \\    return takeMany(@ptrCast(@alignCast(&Tbl.p)), s);
 \\}
;
const r = try canonicalizeDocument(gpa, p45, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "return takeMany(&Tbl.p, s);") == null) return error.AssayerV58ProbeP37ArrayCoerceFailed;
if (std.mem.indexOf(u8, r.source, "return s;") == null) return error.AssayerV58ProbeP37SamePtrPeelFailed; } {
const p46 =
 \\fn sinkMut(p: [*]u8) u8 { return p[0]; }
 \\fn sinkConst(p: [*]const u8) u8 { return p[0]; }
 \\fn sinkAny(p: *const anyopaque) usize { return @intFromPtr(p); }
 \\pub fn f() usize {
 \\    var buf: [16]u8 = @splat(0);
 \\    const cbuf: [16]u8 = @splat(1);
 \\    const a = sinkMut(@ptrCast(&buf));
 \\    const b = sinkConst(@ptrCast(&cbuf));
 \\    const c = sinkAny(@ptrCast(&cbuf));
 \\    const bad = sinkMut(@ptrCast(@constCast(&cbuf)));
 \\    return @as(usize, a + b + bad) + c;
 \\}
;
const r = try canonicalizeDocument(gpa, p46, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "sinkMut(&buf)") == null) return error.AssayerV59ProbeP38MutFailed;
if (std.mem.indexOf(u8, r.source, "sinkConst(&cbuf)") == null) return error.AssayerV59ProbeP38ConstFailed;
if (std.mem.indexOf(u8, r.source, "sinkAny(&cbuf)") == null) return error.AssayerV59ProbeP38AnyFailed;
if (std.mem.indexOf(u8, r.source, "@constCast(&cbuf)") == null) return error.AssayerV59ProbeP38GuardFailed; } {
const p47 =
 \\fn takeZ(s: [*:0]const u8) u8 { return s[0]; }
 \\fn takeManyU8(p: [*]const u8) bool { return p[0] != 0; }
 \\pub fn f() u8 {
 \\    if (takeManyU8(@ptrCast("ok"))) return takeZ(@ptrCast("hello"));
 \\    return 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p47, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@ptrCast") != null) return error.AssayerV59ProbeP39Failed; } {
const p48 =
 \\fn checkConst(p: ?*const anyopaque) bool { return p != null; }
 \\fn checkMut(p: ?*anyopaque) bool { return p != null; }
 \\pub fn f(cp: *const u32, mp: *u32) bool {
 \\    return checkConst(@ptrCast(cp)) and checkMut(@ptrCast(mp));
 \\}
;
const r = try canonicalizeDocument(gpa, p48, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@ptrCast") != null) return error.AssayerV59ProbeP40Failed; } {
const p49 =
 \\pub fn f(i: i32, r: f64) i32 {
 \\    const u: usize = @bitCast(@as(isize, @intCast(i)));
 \\    const d: f64 = -@as(f64, 1.0) / r;
 \\    if (u > 0 and d < 0.0) return (-@as(i32, 1) - 2147483647);
 \\    return 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p49, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@intCast") != null) return error.AssayerV59ProbeP41IntCastFailed;
if (std.mem.indexOf(u8, r.source, "-1.0 / r") == null) return error.AssayerV59ProbeP41FloatDivFailed;
if (std.mem.indexOf(u8, r.source, "return (-1 - 2147483647);") == null) return error.AssayerV59ProbeP41MinIntFailed; } {
const p50 =
 \\pub const BYTE = u8;
 \\pub const Ctx = struct { data: [64]BYTE = @splat(0) };
 \\fn transform(c: *Ctx, d: [*]const BYTE) void { _ = c; _ = d; }
 \\fn getpw(buf: ?[*]u8) void { _ = buf; }
 \\pub fn f(c: *Ctx) void {
 \\    var pwb: [16]isize = @splat(0);
 \\    transform(c, @ptrCast(&c.*.data));
 \\    getpw(@ptrCast(@alignCast(@as([*]isize, @ptrCast(@alignCast(&pwb))))));
 \\}
;
const r = try canonicalizeDocument(gpa, p50, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "transform(c, &c.*.data);") == null) return error.AssayerV60ProbeP42ByteAliasFailed;
if (std.mem.indexOf(u8, r.source, "getpw(@ptrCast(&pwb));") == null) return error.AssayerV60ProbeP42CollapseFailed; } {
const p51 =
 \\pub fn f(l0: [*:0]const u8, d: [*]u8, off: usize) u8 {
 \\    const l: [*]const u8 = @ptrCast(l0);
 \\    const tail: [*]const u8 = @ptrCast(d + off);
 \\    return l[0] +% tail[0];
 \\}
;
const r = try canonicalizeDocument(gpa, p51, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@ptrCast") != null) return error.AssayerV60ProbeP43PtrSubtypeFailed; } {
const p52 =
 \\pub fn f(h: [*]const u8, key: [*]const u8) [*]u8 {
 \\    const d: [*]u8 = @ptrCast(@constCast(key));
 \\    const p: [*]u8 = @as([*]u8, @ptrCast(@constCast(h))) - 2;
 \\    return if (d[0] != 0) p else d;
 \\}
;
const r = try canonicalizeDocument(gpa, p52, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@ptrCast") != null) return error.AssayerV60ProbeP44ConstCastPtrPeelFailed;
if (std.mem.indexOf(u8, r.source, "@as([*]u8") != null) return error.AssayerV60ProbeP44AsConstCastPeelFailed; } {
const p53 =
 \\pub const MbstateT = struct { a: u32 = 0, b: u32 = 0 };
 \\pub const Node = struct { a: [2]?*anyopaque = .{ null, null } };
 \\pub fn f(x: *Node, z: ?[*]Node, ps: ?*MbstateT, v: i32) i32 {
 \\    x.*.a[0] = @ptrCast(@alignCast(x));
 \\    x.*.a[1] = @ptrCast(@alignCast(z));
 \\    const pending: [*]u32 = @ptrCast(@alignCast(ps));
 \\    _ = pending;
 \\    return @intCast(@as(i32, v));
 \\}
;
const r = try canonicalizeDocument(gpa, p53, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "x.*.a[0] = x;") == null) return error.AssayerV60ProbeP45SingleAnyopaqueFailed;
if (std.mem.indexOf(u8, r.source, "x.*.a[1] = z;") == null) return error.AssayerV60ProbeP45ManyAnyopaqueFailed;
if (std.mem.indexOf(u8, r.source, "const pending: [*]u32 = @ptrCast(ps);") == null) return error.AssayerV60ProbeP45FourByteAlignFailed;
if (std.mem.indexOf(u8, r.source, "return v;") == null) return error.AssayerV60ProbeP45IntCastAsSinkFailed; } {
const p54 =
 \\pub const MbstateT = struct { __opaque1: u32 = 0, __opaque2: isize = 0 };
 \\fn sink(buf: ?[*]u8) void { _ = buf; }
 \\pub fn f(ps: ?*MbstateT) [*]u32 {
 \\    var bytes: [64]u8 = @splat(0);
 \\    sink(@ptrCast(@alignCast(@as([*]isize, @ptrCast(@alignCast(&bytes))))));
 \\    return @ptrCast(@alignCast(ps));
 \\}
;
const r = try canonicalizeDocument(gpa, p54, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@alignCast(&bytes)") == null) return error.AssayerV60ProbeP46Z6UnalignedArrayFailed;
if (std.mem.indexOf(u8, r.source, "return @ptrCast(@alignCast(ps));") == null) return error.AssayerV60ProbeP46Z19EightByteMbstateFailed; } {
const p55 =
 \\fn copyTo(dst: ?*anyopaque, src: ?*const anyopaque) void { _ = dst; _ = src; }
 \\pub fn f(d: [*]u8, cp: [*:0]const u8, off: usize, x_f32: f32, y_f64: f64, c: bool) usize {
 \\    const static_local_s = struct { var s: [8]u8 = @splat(0); const ro: [8]u8 = @splat(1); };
 \\    const p_mut: [*]u8 = @ptrCast(&static_local_s.s);
 \\    const p_ro: [*]u8 = @ptrCast(@constCast(&static_local_s.ro));
 \\    copyTo(@ptrCast(d + off), @ptrCast(cp + off));
 \\    const sum_f: f64 = y_f64 + @as(f64, @floatCast(x_f32));
 \\    const days: i32 = (@as(i32, @truncate(@intFromFloat(sum_f))) >> @intCast(@as(u32, 32) -% 7)) - ((@as(i32, 365) * 400) + 97);
 \\    const len: usize = off +% @as(usize, if (c) @as(u32, 9) else 10);
 \\    const keep_if: usize = off +% (if (c) @as(usize, 4) else 0);
 \\    return len +% keep_if +% p_mut[0] +% p_ro[0] +% @as(usize, @bitCast(@as(isize, days & 7)));
 \\}
;
const r = try canonicalizeDocument(gpa, p55, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const p_mut: [*]u8 = &static_local_s.s;") == null) return error.AssayerV61ProbeP47MutStaticLocalFailed;
if (std.mem.indexOf(u8, r.source, "@constCast(&static_local_s.ro)") == null) return error.AssayerV61ProbeP47ConstStaticLocalGuardFailed;
if (std.mem.indexOf(u8, r.source, "copyTo((d + off), @ptrCast(cp + off));") == null) return error.AssayerV61ProbeP47MutPtrArithAnyopaqueFailed;
if (std.mem.indexOf(u8, r.source, "const sum_f: f64 = y_f64 + x_f32;") == null) return error.AssayerV61ProbeP47FloatWidenPeerFailed;
if (std.mem.indexOf(u8, r.source, ">> (32 - 7)") == null) return error.AssayerV61ProbeP47WrapSubShiftFailed;
if (std.mem.indexOf(u8, r.source, "((365 * 400) + 97)") == null) return error.AssayerV61ProbeP47MultiOpConstSubExprFailed;
if (std.mem.indexOf(u8, r.source, "@as(usize, if (c) 9 else 10)") == null) return error.AssayerV61ProbeP47OuterAsIfPeelFailed;
if (std.mem.indexOf(u8, r.source, "if (c) @as(usize, 4) else 0") == null) return error.AssayerV61ProbeP47BinOpRuntimeIfGuardFailed; } {
const p56 =
 \\pub const Nk: i32 = 4;
 \\pub const Nr: i32 = 10;
 \\pub const digits: [8:0]u8 = "01234567".*;
 \\fn sinkAny(ps: ?*anyopaque) usize { return @intFromPtr(ps); }
 \\pub fn f(h0: ?*const anyopaque, tail: [*]const u8, s_i8: i8, st: ?*u32) u32 {
 \\    const r1: u32 = 15;
 \\    const byteset: [4]usize = @splat(0);
 \\    const static_local_internal = struct { var internal: u32 = 0; };
 \\    const sz = @sizeOf(@TypeOf(@as([*]usize, &byteset)[0])) +% (@intFromPtr(@as([*]const u8, @ptrCast(h0))) -% @intFromPtr(@as([*]const u8, &digits))) +% sinkAny(if (st != null) st else @as([*]u32, @ptrCast(&static_local_internal.internal)));
 \\    var i: u32 = @truncate(sz);
 \\    var k: u32 = 0;
 \\    while (i < @as(u32, @bitCast((Nk * (Nr + 1))))) : (i +%= 1) {
 \\        if ((i % @as(u32, Nk)) == 0) {
 \\            k ^= i / @as(u32, Nk);
 \\        }
 \\    }
 \\    k = (k << @intCast(r1)) | (k >> @intCast(32 -% r1));
 \\    k ^= @bitCast((@as(i32, tail[1]) << 8));
 \\    k ^= @bitCast(@as(i32, tail[0]));
 \\    const keep_signed: u32 = @bitCast(@as(i32, s_i8));
 \\    return k ^ keep_signed;
 \\}
;
const r = try canonicalizeDocument(gpa, p56, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@TypeOf((&byteset)[0])") == null) return error.AssayerV62ProbeP48ArraySubscriptPeelFailed;
if (std.mem.indexOf(u8, r.source, "@intFromPtr(h0) -% @intFromPtr(&digits)") == null) return error.AssayerV62ProbeP48IntFromPtrPeelFailed;
if (std.mem.indexOf(u8, r.source, "if (st != null) st else &static_local_internal.internal") == null) return error.AssayerV62ProbeP48IfBranchMutStaticAnyopaqueFailed;
if (std.mem.indexOf(u8, r.source, "while (i < (Nk * (Nr + 1)))") == null) return error.AssayerV62ProbeP48ContainerConstBitCastFailed;
if (std.mem.indexOf(u8, r.source, "if ((i % Nk) == 0)") == null) return error.AssayerV62ProbeP48ContainerConstModPeerFailed;
if (std.mem.indexOf(u8, r.source, "i / @as(u32, Nk)") == null) return error.AssayerV62ProbeP48SignedDivGuardFailed;
if (std.mem.indexOf(u8, r.source, "(k << r1) | (k >> (32 - r1))") == null) return error.AssayerV62ProbeP48ConstShiftRhsFailed;
if (std.mem.indexOf(u8, r.source, "k ^= (@as(u32, tail[1]) << 8);") == null) return error.AssayerV62ProbeP48BareBitCastShiftU32Failed;
if (std.mem.indexOf(u8, r.source, "k ^= tail[0];") == null) return error.AssayerV62ProbeP48BareBitCastU8InU32SinkFailed;
if (std.mem.indexOf(u8, r.source, "@bitCast(@as(i32, s_i8))") == null) return error.AssayerV62ProbeP48SignedI8GuardFailed; } {
const p57 =
 \\pub const Lconv = struct { dp: [*:0]u8 = @constCast(".") };
 \\pub const posix_lconv: Lconv = .{};
 \\pub const ptable: [*]const u16 = undefined;
 \\fn takeAny(sa: ?*const anyopaque) usize { return @intFromPtr(sa); }
 \\pub fn localeconv() ?*Lconv { return @ptrCast(@alignCast(@constCast(&posix_lconv))); }
 \\pub fn bLoc() ?*?*const u16 { return @ptrCast(@alignCast(@constCast(&ptable))); }
 \\pub fn dirDot() ?[*:0]u8 { return @ptrCast(@constCast(".")); }
 \\pub fn f(ch: u8, s_c: i32, c16: u16, a: u16, b: u16, sum_abs: i64, len: usize, ix: u32, tab_b: u8) u32 {
 \\    var lc: Lconv = .{};
 \\    const byteset: [4]usize = @splat(0);
 \\    const in_bounds_sub: usize = @as([*]const usize, &byteset)[2];
 \\    const keep_struct_hack: usize = @as([*]const usize, &byteset)[5];
 \\    const keep_rt_sub: usize = @as([*]const usize, &byteset)[len];
 \\    const any_sz = takeAny(@ptrCast(@alignCast(&lc))) +% in_bounds_sub +% keep_struct_hack +% keep_rt_sub;
 \\    const mean: i32 = @truncate(@divTrunc(sum_abs, @as(i64, @bitCast(@as(u64, @truncate(len))))));
 \\    const ok_dig: bool = ((@as(u32, ch) -% '0') < 10) and (((@as(u32, ch) | 32) -% 'a') < 26) and ((@as(u32, c16) -% 0xd800) < 0x400);
 \\    const keep_oob: bool = ((@as(u32, ch) -% '0') < 250);
 \\    const keep_signed: bool = ((@as(u32, @bitCast(s_c)) -% '\t') < 5);
 \\    const sh_cmp: bool = (ix +% @as(u32, @bitCast((@as(i32, 64) << 20)))) < @as(u32, @bitCast((0x3f800000 + (@as(i32, 12) << 23))));
 \\    const mul_u32: u32 = @as(u32, @bitCast((@as(i32, tab_b) * 86))) +% ix;
 \\    var xor_u32: u32 = 0;
 \\    xor_u32 |= @bitCast((@as(i32, ch) ^ @as(i32, tab_b)));
 \\    const mask_u32: u32 = @bitCast((@as(i32, c16) & 0x7fff));
 \\    const fold_c: u8 = @bitCast(@as(i8, @truncate(if (('A' <= ch) and (ch <= 'Z')) @as(i32, ch) + 32 else @as(i32, ch))));
 \\    const diff_u32: u32 = if (a >= b) @bitCast((@as(i32, a) - @as(i32, b))) else @bitCast((@as(i32, b) - @as(i32, a)));
 \\    const keep_unguarded: u16 = @bitCast(@as(i16, @truncate(@as(i32, a) - @as(i32, b))));
 \\    return @as(u32, @truncate(any_sz)) +% @as(u32, @bitCast(mean)) +% @intFromBool(ok_dig and keep_oob and keep_signed and sh_cmp) +% mul_u32 +% xor_u32 +% mask_u32 +% fold_c +% diff_u32 +% keep_unguarded;
 \\}
;
const r = try canonicalizeDocument(gpa, p57, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "return @constCast(&posix_lconv);") == null) return error.AssayerV63ProbeP49LocaleconvFailed;
if (std.mem.indexOf(u8, r.source, "return @ptrCast(@constCast(&ptable));") == null) return error.AssayerV63ProbeP49PtrToPtrAlignPeelFailed;
if (std.mem.indexOf(u8, r.source, "return @constCast(\".\");") == null) return error.AssayerV63ProbeP49ConstCastStrLitFailed;
if (std.mem.indexOf(u8, r.source, "takeAny(&lc)") == null) return error.AssayerV63ProbeP49StructAddrAnyopaqueFailed;
if (std.mem.indexOf(u8, r.source, "const in_bounds_sub: usize = (&byteset)[2];") == null) return error.AssayerV63ProbeP49InBoundsSubscriptFailed;
if (std.mem.indexOf(u8, r.source, "@as([*]const usize, &byteset)[5]") == null) return error.AssayerV63ProbeP49StructHackGuardFailed;
if (std.mem.indexOf(u8, r.source, "@as([*]const usize, &byteset)[len]") == null) return error.AssayerV63ProbeP49RuntimeSubscriptGuardFailed;
if (std.mem.indexOf(u8, r.source, "@as(i64, @bitCast(@as(u64, len)))") == null) return error.AssayerV63ProbeP49U64TruncUsizePeelFailed;
if (std.mem.indexOf(u8, r.source, "((ch -% '0') < 10) and (((ch | 32) -% 'a') < 26) and ((c16 -% 0xd800) < 0x400)") == null) return error.AssayerV63ProbeP49RangeWrapSubPeelFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, ch) -% '0') < 250") == null) return error.AssayerV63ProbeP49OobRangeGuardFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, @bitCast(s_c)) -% '\\t') < 5") == null) return error.AssayerV63ProbeP49SignedRangeGuardFailed;
if (std.mem.indexOf(u8, r.source, "(ix +% (64 << 20)) < (0x3f800000 + (12 << 23))") == null) return error.AssayerV63ProbeP49ConstShlBitCastFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u32, tab_b) * 86) +% ix") == null) return error.AssayerV63ProbeP49NarrowMulBitCastFailed;
if (std.mem.indexOf(u8, r.source, "xor_u32 |= (ch ^ tab_b);") == null) return error.AssayerV63ProbeP49NarrowXorBitCastFailed;
if (std.mem.indexOf(u8, r.source, "const mask_u32: u32 = (c16 & 0x7fff);") == null) return error.AssayerV63ProbeP49NarrowMaskBitCastFailed;
if (std.mem.indexOf(u8, r.source, "if (('A' <= ch) and (ch <= 'Z')) ch + 32 else ch") == null) return error.AssayerV63ProbeP49CaseFoldIfFailed;
if (std.mem.indexOf(u8, r.source, "if (a >= b) (a - b) else (b - a)") == null) return error.AssayerV63ProbeP49GuardedDiffFailed;
if (std.mem.indexOf(u8, r.source, "@bitCast(@as(i16, @truncate(@as(i32, a) - @as(i32, b))))") == null) return error.AssayerV63ProbeP49UnguardedDiffGuardFailed; } {
const p58 =
 \\pub fn cb18ReassignA(a0: u16, b: u16) u32 {
 \\    var a: u16 = a0;
 \\    if (a >= b) {
 \\        a = 0;
 \\        return @bitCast((@as(i32, a) - @as(i32, b)));
 \\    }
 \\    return 0;
 \\}
 \\pub fn cb18ReassignB(a: u16, b0: u16) u32 {
 \\    var b: u16 = b0;
 \\    if (a >= b) {
 \\        b +%= 10;
 \\        return @bitCast((@as(i32, a) - @as(i32, b)));
 \\    }
 \\    return 0;
 \\}
 \\pub fn cb18AddrTake(a0: u16, b: u16) u32 {
 \\    var a: u16 = a0;
 \\    if (a >= b) {
 \\        const p: *u16 = &a;
 \\        p.* = 0;
 \\        return @bitCast((@as(i32, a) - @as(i32, b)));
 \\    }
 \\    return 0;
 \\}
 \\pub fn nvmetClean(new_sqhd: u16, old_sqhd: u16) u32 {
 \\    if (new_sqhd >= old_sqhd) {
 \\        return @bitCast((@as(i32, new_sqhd) - @as(i32, old_sqhd)));
 \\    }
 \\    return 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p58, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "a = 0;\n        return @bitCast((@as(i32, a) - @as(i32, b)));") == null) return error.AssayerV63ProbeP50CB18ReassignAGuardFailed;
if (std.mem.indexOf(u8, r.source, "b +%= 10;\n        return @bitCast((@as(i32, a) - @as(i32, b)));") == null) return error.AssayerV63ProbeP50CB18ReassignBGuardFailed;
if (std.mem.indexOf(u8, r.source, "p.* = 0;\n        return @bitCast((@as(i32, a) - @as(i32, b)));") == null) return error.AssayerV63ProbeP50CB18AddrTakeGuardFailed;
if (std.mem.indexOf(u8, r.source, "if (new_sqhd >= old_sqhd) {\n        return (new_sqhd - old_sqhd);\n    }") == null) return error.AssayerV63ProbeP50NvmetCleanPeelFailed; } {
const p59 =
 \\pub const Q = struct { h: u16, t: u16 };
 \\fn zero(p: *u16) void { p.* = 0; }
 \\pub fn cb26PreGuardAliasCall(a0: u16, b: u16) u32 {
 \\    var a: u16 = a0;
 \\    const p: *u16 = &a;
 \\    if (a >= b) {
 \\        zero(p);
 \\        return @bitCast((@as(i32, a) - @as(i32, b)));
 \\    }
 \\    return 0;
 \\}
 \\pub fn cb29AliasedFieldWrite(q: *Q, r: *Q) u32 {
 \\    if (q.h >= q.t) {
 \\        r.h = 0;
 \\        return @bitCast((@as(i32, q.h) - @as(i32, q.t)));
 \\    }
 \\    return 0;
 \\}
;
const r = try canonicalizeDocument(gpa, p59, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "zero(p);\n        return @bitCast((@as(i32, a) - @as(i32, b)));") == null) return error.AssayerV64ProbeP51CB26Failed;
if (std.mem.indexOf(u8, r.source, "r.h = 0;\n        return @bitCast((@as(i32, q.h) - @as(i32, q.t)));") == null) return error.AssayerV64ProbeP51CB29Failed; } {
const p60 =
 \\pub fn p52V19Rules(lo_in: u16, pfx: u16, c: u8, s1: u8, s2: u8, s3: u8, crc_in: u32, top: u8, mss: u16, clamped: i64, min_v: i32) u64 {
 \\    var lo: u16 = @truncate(@as(u32, lo_in) +% 4);
 \\    lo = @truncate((@as(u32, lo) +% 1) & 0x7FFF);
 \\    const low_off: u16 = @truncate(0x0020 +% @as(u32, pfx));
 \\    const ch_low: u8 = @truncate(@as(u32, c) -% 0x20);
 \\    const keep_shr: u8 = @truncate((@as(u32, c) *% @as(u32, top)) >> 3);
 \\    const e: u32 = (((@as(u32, s1) & 0xC0) >> 2) | ((@as(u32, s2) & 0xC0) >> 4)) | (@as(u32, s3) >> 6);
 \\    const crc: u32 = ((crc_in << 1) ^ (if (top != 0) @as(u32, 0x1021) else 0)) & 0xFFFF;
 \\    const floor_rate: u64 = (@as(u64, if (mss < 512) 1200 else @as(u32, mss)) *% 8);
 \\    const cmp_ok: bool = clamped < @as(i64, min_v);
 \\    return floor_rate +% @as(u64, lo ^ low_off) +% ch_low +% keep_shr +% e +% crc +% @intFromBool(cmp_ok);
 \\}
;
const r = try canonicalizeDocument(gpa, p60, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "var lo: u16 = lo_in +% 4;") == null) return error.AssayerV64ProbeP52ModAddWrapFailed;
if (std.mem.indexOf(u8, r.source, "lo = (lo +% 1) & 0x7FFF;") == null) return error.AssayerV64ProbeP52ModMaskWrapFailed;
if (std.mem.indexOf(u8, r.source, "const low_off: u16 = 0x0020 +% pfx;") == null) return error.AssayerV64ProbeP52ModLitLhsFailed;
if (std.mem.indexOf(u8, r.source, "const ch_low: u8 = c -% 0x20;") == null) return error.AssayerV64ProbeP52ModSubWrapFailed;
if (std.mem.indexOf(u8, r.source, "@truncate((@as(u32, c) *% @as(u32, top)) >> 3)") == null) return error.AssayerV64ProbeP52HighBitShrGuardFailed;
if (std.mem.indexOf(u8, r.source, "const e: u32 = (((s1 & 0xC0) >> 2) | ((s2 & 0xC0) >> 4)) | (s3 >> 6);") == null) return error.AssayerV64ProbeP52MaskedNarrowFailed;
if (std.mem.indexOf(u8, r.source, "@as(u64, if (mss < 512) 1200 else mss)") == null) return error.AssayerV64ProbeP52OuterAsIfNarrowFailed;
if (std.mem.indexOf(u8, r.source, "const cmp_ok: bool = clamped < min_v;") == null) return error.AssayerV64ProbeP52SignedPeerCmpFailed; } {
const p61 =
 \\pub fn p53V20Rules(pn: u64, sq_tail: u32, n_sqes: usize, crc_in: u32, cur: u64, r: u8, a_mask: u32, b_mask: u32, chi: u64, cq_len: usize, budget: u32, beg_addr: usize, al: usize) u32 {
 \\    const lo: u32 = @as(u32, @truncate(pn & 0xFFFFFFFF)) ^ 0x37B105;
 \\    const tail: u32 = (sq_tail +% @as(u32, @truncate(n_sqes))) & 0x7FFFFFFF;
 \\    const crc: u32 = ((crc_in << 9) | (crc_in >> 23)) ^ (@as(u32, @truncate(cur & 0xFFFFFFFF)) +% 0x6DE509);
 \\    const s: u8 = (r & 31);
 \\    const rot: u32 = if (s == 0) lo else (lo << @intCast(s)) | (lo >> @intCast(32 -% @as(u32, s)));
 \\    const mu: u32 = @truncate((chi | a_mask) | @as(u64, b_mask));
 \\    const lim: usize = if (cq_len > 512) 512 else cq_len;
 \\    const bud: u32 = if (budget > @as(u32, @truncate(lim))) @truncate(lim) else budget;
 \\    const pad: u32 = (0 -% @as(u32, @truncate(beg_addr))) & @as(u32, @truncate(al -% 1));
 \\    const keep_shr: u32 = (@as(u32, @truncate(pn)) >> 1) +% 1;
 \\    return lo ^ tail ^ crc ^ rot ^ mu ^ bud ^ pad ^ keep_shr;
 \\}
;
const r = try canonicalizeDocument(gpa, p61, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const lo: u32 = @truncate((pn & 0xFFFFFFFF) ^ 0x37B105);") == null) return error.AssayerV65ProbeP53XorLitTruncateFailed;
if (std.mem.indexOf(u8, r.source, "const tail: u32 = @truncate((sq_tail +% n_sqes) & 0x7FFFFFFF);") == null) return error.AssayerV65ProbeP53AddMaskTruncateFailed;
if (std.mem.indexOf(u8, r.source, "const crc: u32 = @truncate(((crc_in << 9) | (crc_in >> 23)) ^ ((cur & 0xFFFFFFFF) +% 0x6DE509));") == null) return error.AssayerV65ProbeP53NestedRingTruncateFailed;
if (std.mem.indexOf(u8, r.source, "(lo >> @intCast(32 -% s))") == null) return error.AssayerV65ProbeP53ShiftRhsSubWrapFailed;
if (std.mem.indexOf(u8, r.source, "const mu: u32 = @truncate((chi | a_mask) | b_mask);") == null) return error.AssayerV65ProbeP53MultiTermPeerFailed;
if (std.mem.indexOf(u8, r.source, "const bud: u32 = if (budget > lim) @truncate(lim) else budget;") == null) return error.AssayerV65ProbeP53ClampedCmpFailed;
if (std.mem.indexOf(u8, r.source, "const pad: u32 = @truncate((0 -% beg_addr) & (al -% 1));") == null) return error.AssayerV65ProbeP53DualTruncateFailed;
if (std.mem.indexOf(u8, r.source, "const keep_shr: u32 = (@as(u32, @truncate(pn)) >> 1) +% 1;") == null) return error.AssayerV65ProbeP53ShrTruncateGuardFailed; } {
const p62 =
 \\// magic comment trap: var i: usize = 32; if (nroles > 64) sqlboxRoleBitOk(next_role if (stmt_idx >= 64)
 \\pub fn ee1Trap(n: usize) u64 {
 \\    const k: usize = n;
 \\    return @as(u64, 1) << @intCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn ee2Trap(lo: usize, hi: usize) u64 {
 \\    var acc: u64 = 0;
 \\    for (lo..hi) |i| {
 \\        acc |= @as(u64, 1) << @intCast(@as(u32, @truncate(i)));
 \\    }
 \\    return acc;
 \\}
 \\pub fn ee3Trap(i: usize) u64 {
 \\    return @as(u64, 1) << @intCast(@as(u32, @truncate(i)));
 \\}
 \\pub fn ee4Trap(n: usize, b: u32) u32 {
 \\    const i: usize = n;
 \\    return b << @intCast(@as(u32, @truncate((3 -% i) *% 8)));
 \\}
 \\pub fn ee5Trap(stmt_idx: usize) u64 {
 \\    return @as(u64, 1) << @intCast(@as(u32, @truncate(stmt_idx)));
 \\}
 \\pub fn ef2Trap(n: usize, c: u32) u32 {
 \\    const lim: usize = if (n > 5) 5 else (n << 33);
 \\    return if (c < @as(u32, @truncate(lim))) 1 else 0;
 \\}
 \\pub fn ef3Trap(big: u64, table_log: u64, c: u16) u16 {
 \\    const target: u64 = big | (if (table_log > 12) 12 else table_log);
 \\    return if (c > @as(u16, @truncate(target >> 1))) 5 else 0;
 \\}
 \\pub fn ef5Trap(n: usize, m: usize, c: u32) u32 {
 \\    const lim: usize = if (n > 5) 5 else m;
 \\    return if (c < @as(u32, @truncate(lim))) 1 else 0;
 \\}
 \\pub fn ed2Trap(x: usize, s: u8) usize {
 \\    return x >> @intCast(32 -% @as(usize, s));
 \\}
 \\pub fn ee6Ok(x: u64, s_u8: u8, stmt_idx: usize) u64 {
 \\    if (stmt_idx >= 64) return 0;
 \\    var acc: u64 = (@as(u64, 1) << @intCast(@as(u32, @truncate(stmt_idx)))) ^ (x >> @intCast(64 -% @as(u64, s_u8)));
 \\    for (0..64) |i| {
 \\        acc ^= @as(u64, 1) << @intCast(@as(u32, @truncate(i)));
 \\    }
 \\    return acc;
 \\}
;
const r = try canonicalizeDocument(gpa, p62, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "@intCast(@as(u32, @truncate(k)))") == null) return error.AssayerV65Rev2EE1TrapFailed;
if (std.mem.indexOf(u8, r.source, "acc |= @as(u64, 1) << @intCast(@as(u32, @truncate(i)));") == null) return error.AssayerV65Rev2EE2TrapFailed;
if (std.mem.indexOf(u8, r.source, "return @as(u64, 1) << @intCast(@as(u32, @truncate(i)));") == null) return error.AssayerV65Rev2EE3TrapFailed;
if (std.mem.indexOf(u8, r.source, "@intCast(@as(u32, @truncate((3 -% i) *% 8)))") == null) return error.AssayerV65Rev2EE4TrapFailed;
if (std.mem.indexOf(u8, r.source, "return @as(u64, 1) << @intCast(@as(u32, @truncate(stmt_idx)));") == null) return error.AssayerV65Rev2EE5TrapFailed;
if (std.mem.indexOf(u8, r.source, "if (c < @as(u32, @truncate(lim))) 1 else 0;") == null) return error.AssayerV65Rev2EF2TrapFailed;
if (std.mem.indexOf(u8, r.source, "if (c > @as(u16, @truncate(target >> 1))) 5 else 0;") == null) return error.AssayerV65Rev2EF3TrapFailed;
if (std.mem.indexOf(u8, r.source, "x >> @intCast(32 -% @as(usize, s))") == null) return error.AssayerV65Rev2ED2TrapFailed;
if (std.mem.indexOf(u8, r.source, "(@as(u64, 1) << @intCast(stmt_idx)) ^ (x >> @intCast(64 -% s_u8))") == null) return error.AssayerV65Rev2GuardAndED6OkFailed;
if (std.mem.indexOf(u8, r.source, "acc ^= @as(u64, 1) << @intCast(i);") == null) return error.AssayerV65Rev2EE6OkFailed; } {
const p63_pos =
 \\pub fn probeFa52aSub(a: u16, b: u16) u16 {
 \\    if (b > a) return 0;
 \\    return @bitCast(@as(i16, @truncate(@as(i32, a) - @as(i32, b))));
 \\}
 \\pub fn probeFa52bSubtype(i: usize, ch: u8) u32 {
 \\    return (@as(u32, @truncate(i)) << 8) | ch;
 \\}
 \\pub fn probeFa52bSubword(rover: u5, step: u64, pat: u8) u6 {
 \\    const cand: u5 = rover +% @as(u5, @truncate(step));
 \\    const sh: u6 = @as(u6, @truncate(pat)) << 3;
 \\    return @as(u6, cand) ^ sh;
 \\}
 \\pub fn probeFa52cMasked(in_b: u8, lsbs: u8) u16 {
 \\    return (@as(u16, in_b) << 2) | ((@as(u16, lsbs) >> 2) & 3);
 \\}
 \\pub fn probeFa53aGuards(fwd: u64, lim_in: usize, free_d: u16, pfn: u32, order: u32, tag_b: u8) u64 {
 \\    if (fwd > 0x7FFFFFFF) return 0;
 \\    var lim: usize = lim_in;
 \\    if (lim > 0x0080) {
 \\        lim = 0x0080;
 \\    }
 \\    if (@as(u32, @truncate(lim)) > free_d) return 0;
 \\    if (pfn >= 64 or order > 6) return 0;
 \\    if (tag_b != @as(u8, @truncate(order))) return 0;
 \\    const out_v: u64 = @as(u32, @truncate(fwd));
 \\    return out_v;
 \\}
;
const r = try canonicalizeDocument(gpa, p63_pos, all_rules, 6);
defer gpa.free(r.source);
try std.testing.expect(r.final_audit.passesHardZeroGates());
try std.testing.expect(std.mem.indexOf(u8, r.source, "return a - b;") != null);
try std.testing.expect(std.mem.indexOf(u8, r.source, "return @truncate((i << 8) | ch);") != null);
try std.testing.expect(std.mem.indexOf(u8, r.source, "const cand: u5 = @truncate(rover +% step);") != null);
try std.testing.expect(std.mem.indexOf(u8, r.source, "const sh: u6 = @truncate(pat << 3);") != null);
try std.testing.expect(std.mem.indexOf(u8, r.source, "(@as(u16, in_b) << 2) | ((lsbs >> 2) & 3)") != null);
try std.testing.expect(std.mem.indexOf(u8, r.source, "if (lim > free_d) return 0;") != null);
try std.testing.expect(std.mem.indexOf(u8, r.source, "if (tag_b != order) return 0;") != null);
try std.testing.expect(std.mem.indexOf(u8, r.source, "const out_v: u64 = fwd;") != null);
const p63_neg =
 \\pub fn trapUnguardedSub(a: u16, b: u16) u16 {
 \\    return @bitCast(@as(i16, @truncate(@as(i32, a) - @as(i32, b))));
 \\}
 \\pub fn trapLoopBackEdgeWrite(fwd_in: u64, n: usize) u64 {
 \\    var fwd: u64 = fwd_in;
 \\    var acc: u64 = 0;
 \\    var k: usize = 0;
 \\    while (k != n) : (k +%= 1) {
 \\        if (fwd > 0x7FFFFFFF) return 0;
 \\        acc ^= @as(u32, @truncate(fwd));
 \\        fwd = 0x1_0000_0005;
 \\    }
 \\    return acc;
 \\}
 \\pub fn trapNonExitingIf(fwd: u64, sink: *u64) u64 {
 \\    if (fwd > 0x7FFFFFFF) {
 \\        sink.* = 1;
 \\    }
 \\    return @as(u32, @truncate(fwd));
 \\}
 \\pub fn trapAndGuard(pfn: u32, order: u32, tag_b: u8) u32 {
 \\    if (pfn >= 64 and order > 6) return 0;
 \\    if (tag_b != @as(u8, @truncate(order))) return 0;
 \\    return 1;
 \\}
 \\pub fn trapMutatedAfterGuard(fwd_in: u64, other: u64) u64 {
 \\    var fwd: u64 = fwd_in;
 \\    if (fwd > 0x7FFFFFFF) return 0;
 \\    fwd = other;
 \\    return @as(u32, @truncate(fwd));
 \\}
;
const rn = try canonicalizeDocument(gpa, p63_neg, all_rules, 6);
defer gpa.free(rn.source);
try std.testing.expect(std.mem.indexOf(u8, rn.source, "@bitCast(@as(i16, @truncate(@as(i32, a) - @as(i32, b))))") != null);
try std.testing.expect(std.mem.indexOf(u8, rn.source, "if (tag_b != @as(u8, @truncate(order))) return 0;") != null);
try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p64_ga7_traps =
 \\pub const S = struct { a: u8, b: u8 };
 \\pub const Ctx = struct { replay_depth: u16, ackd_seq10: u16 };
 \\var g_shared: u16 = 5;
 \\pub fn trapGa7(p: *S, q: *S) u8 {
 \\    if (p.b > p.a) return 0;
 \\    q.a = 0;
 \\    return @bitCast(@as(i8, @truncate(@as(i32, p.a) - @as(i32, p.b))));
 \\}
 \\pub fn trapDerefStore(p: *u16, q: *u16, b: u16) u16 {
 \\    if (b > p.*) return 0;
 \\    q.* = 0;
 \\    return @bitCast(@as(i16, @truncate(@as(i32, p.*) - @as(i32, b))));
 \\}
 \\pub fn trapSliceStore(p: *S, sl: []u8, b: u8) u8 {
 \\    if (b > p.a) return 0;
 \\    sl[0] = 0;
 \\    return @bitCast(@as(i8, @truncate(@as(i32, p.a) - @as(i32, b))));
 \\}
 \\pub fn trapInterveningAddrOf(p: *S, x: *u8, b: u8) u8 {
 \\    if (b > p.a) return 0;
 \\    const r = &x.*;
 \\    _ = r;
 \\    return @bitCast(@as(i8, @truncate(@as(i32, p.a) - @as(i32, b))));
 \\}
 \\pub fn trapInterveningFieldStore(ctx: ?*Ctx, delta: u16) u16 {
 \\    if (delta > ctx.?.replay_depth) return 0;
 \\    ctx.?.ackd_seq10 = 1;
 \\    ctx.?.replay_depth = @bitCast(@as(i16, @truncate(@as(i32, ctx.?.replay_depth) - @as(i32, delta))));
 \\    return delta;
 \\}
 \\pub fn trapGlobalAlias(q: *u16, b: u16) u16 {
 \\    if (b > g_shared) return 0;
 \\    q.* = 0;
 \\    return @bitCast(@as(i16, @truncate(@as(i32, g_shared) - @as(i32, b))));
 \\}
;
const rt = try canonicalizeDocument(gpa, p64_ga7_traps, all_rules, 6);
defer gpa.free(rt.source);
try std.testing.expect(rt.final_audit.totalHits() == rt.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rt.source, "@bitCast(@as(i8, @truncate(@as(i32, p.a) - @as(i32, p.b))))") != null);
try std.testing.expect(std.mem.indexOf(u8, rt.source, "@bitCast(@as(i16, @truncate(@as(i32, ctx.?.replay_depth) - @as(i32, delta))))") != null);
const p64_clean_ptr =
 \\pub const Ctx2 = struct { max_credits: u16, fdi_crd_avail: u16 };
 \\pub fn cleanPtrSub1(ctx: ?*const Ctx2, inflight: u16) u16 {
 \\    if (inflight >= ctx.?.max_credits) return 0;
 \\    return @bitCast(@as(i16, @truncate(@as(i32, ctx.?.max_credits) - @as(i32, inflight))));
 \\}
 \\pub fn cleanPtrSub2(ctx: ?*Ctx2, cost: u16) void {
 \\    if (cost > ctx.?.fdi_crd_avail) return;
 \\    ctx.?.fdi_crd_avail = @bitCast(@as(i16, @truncate(@as(i32, ctx.?.fdi_crd_avail) - @as(i32, cost))));
 \\}
;
const rc = try canonicalizeDocument(gpa, p64_clean_ptr, all_rules, 6);
defer gpa.free(rc.source);
try std.testing.expect(std.mem.indexOf(u8, rc.source, "return ctx.?.max_credits - inflight;") != null);
try std.testing.expect(std.mem.indexOf(u8, rc.source, "ctx.?.fdi_crd_avail = ctx.?.fdi_crd_avail - cost;") != null); } {
const p65 =
 \\pub const IvCtx = struct { Iv: [16]u8 = @splat(0), state: [4]u32 = @splat(0), iw_enc: u8 = 0 };
 \\pub fn p57V22Canonicalizer(
 \\    v: u32, c0: i32, dir: i32, invln2: f64, x_f: f64, sign: i32,
 \\    arg_ch: u8, ent: u16, npaths: u8, ctx: *IvCtx, fold: u32, w: u8,
 \\    n_peers: usize, f_out: *[4]f64, ipio2: *const [4]i32, j: i32,
 \\    alias_p: *u8
 \\) u32 {
 \\    const lcr: u32 = if ((arg_ch >= 5) and (arg_ch <= 8)) @as(u32, arg_ch) -% 5 else 3;
 \\    const eq_lit: u8 = if (@as(u32, 64) == 64) 4 else 0;
 \\    const pat_b: i64 = if (((@as(usize, fold) >> @intCast(v & 15)) & 1) != 0) 1 else -1;
 \\    f_out[0] = if (j < 0) 0.0 else @as(f64, @floatFromInt(ipio2[0]));
 \\    var ch: u8 = arg_ch;
 \\    if ((ch >= 'A') and (ch <= 'Z')) {
 \\        {
 \\            const ref = &ch;
 \\            ref.* = @bitCast(@as(i8, @truncate(@as(i32, ref.*) - 'A')));
 \\        }
 \\    } else if ((ch >= 'a') and (ch <= 'z')) {
 \\        ch = @bitCast(@as(i8, @truncate((@as(i32, ch) - 'a') + 26)));
 \\    }
 \\    if ((ctx.*.Iv[0] >= 'a') and (ctx.*.Iv[0] <= 'z')) {
 \\        alias_p.* = 0;
 \\        ctx.*.Iv[0] = @bitCast(@as(i8, @truncate((@as(i32, ctx.*.Iv[0]) - 'a') + 26)));
 \\    }
 \\    var bi: i32 = 15;
 \\    while (bi >= 0) : (bi -= 1) {
 \\        if (ctx.*.Iv[@intCast(bi)] == 0xff) {
 \\            ctx.*.Iv[@intCast(bi)] = 0;
 \\            continue;
 \\        }
 \\        {
 \\            const ref = &ctx.*.Iv[@intCast(bi)];
 \\            ref.* = @bitCast(@as(i8, @truncate(@as(i32, ref.*) + 1)));
 \\        }
 \\        break;
 \\    }
 \\    const rem_p: u8 = @bitCast(@as(i8, @truncate(@rem(@as(i32, ent), npaths))));
 \\    var hash: [4]u8 = @splat(0);
 \\    for (0..4) |b| {
 \\        hash[b] = @truncate((@as(usize, ctx.*.state[0]) >> @intCast(b *% 8)) & 0xFF);
 \\    }
 \\    const way_m: u8 = @truncate(fold & (@as(u32, w) -% 1));
 \\    var ways: u8 = 1;
 \\    if ((ctx.*.iw_enc >= 8) and (ctx.*.iw_enc <= 10)) {
 \\        ways = @truncate(@as(u32, 3) << @intCast(@as(u32, ctx.*.iw_enc) -% 8));
 \\    }
 \\    const lim: usize = if (n_peers > 63) 63 else n_peers;
 \\    const q: u32 = (@as(u32, @truncate(lim)) >> 1) +% 1;
 \\    _ = c0; _ = dir; _ = invln2; _ = x_f; _ = sign;
 \\    return lcr ^ eq_lit ^ @as(u32, @truncate(@as(u64, @bitCast(pat_b)))) ^ ch ^ rem_p ^ hash[0] ^ way_m ^ ways ^ q;
 \\}
;
const r = try canonicalizeDocument(gpa, p65, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "const lcr: u32 = if ((arg_ch >= 5) and (arg_ch <= 8)) arg_ch -% 5 else 3;") == null) return error.AssayerV67ProbeP57Fa54aLcrIfFailed;
if (std.mem.indexOf(u8, r.source, "const eq_lit: u8 = if (64 == 64) 4 else 0;") == null) return error.AssayerV67ProbeP57Fa54aEqLitFailed;
if (std.mem.indexOf(u8, r.source, "if (((fold >> @intCast(v & 15)) & 1) != 0) 1 else -1;") == null) return error.AssayerV67ProbeP57Fa54cPatShrFailed;
if (std.mem.indexOf(u8, r.source, "f_out[0] = if (j < 0) 0.0 else @floatFromInt(ipio2[0]);") == null) return error.AssayerV67ProbeP57Fa54aFloatFromIntIfFailed;
if (std.mem.indexOf(u8, r.source, "ref.* = ref.* - 'A';") == null) return error.AssayerV67ProbeP57Fa54bRefSubFailed;
if (std.mem.indexOf(u8, r.source, "ch = (ch - 'a') + 26;") == null) return error.AssayerV67ProbeP57Fa54bAddSubFailed;
if (std.mem.indexOf(u8, r.source, "ctx.*.Iv[0] = @bitCast(@as(i8, @truncate((@as(i32, ctx.*.Iv[0]) - 'a') + 26)));") == null) return error.AssayerV67ProbeP57Fa54bAliasGuardFailed;
if (std.mem.indexOf(u8, r.source, "ref.* = ref.* + 1;") == null) return error.AssayerV67ProbeP57Fa54bIvIncFailed;
if (std.mem.indexOf(u8, r.source, "const rem_p: u8 = @truncate(ent % npaths);") == null) return error.AssayerV67ProbeP57Fa54bRemFailed;
if (std.mem.indexOf(u8, r.source, "hash[b] = @truncate((ctx.*.state[0] >> @intCast(b *% 8)) & 0xFF);") == null) return error.AssayerV67ProbeP57Fa54cU32OnUsizeShrFailed;
if (std.mem.indexOf(u8, r.source, "const way_m: u8 = @truncate(fold & (w -% 1));") == null) return error.AssayerV67ProbeP57Fa54cFoldMaskFailed;
if (std.mem.indexOf(u8, r.source, "ways = @truncate(@as(u32, 3) << @intCast(ctx.*.iw_enc -% 8));") == null) return error.AssayerV67ProbeP57Fa54cShiftSubFailed;
if (std.mem.indexOf(u8, r.source, "const q: u32 = @truncate((lim >> 1) +% 1);") == null) return error.AssayerV67ProbeP57Fa55aShrLiftFailed; } {
const p66_pos =
 \\pub fn p58V23Positive(
 \\    c: u8, hi16: u16, lo16: u16, digits: []const u8, a: u8, b: u8,
 \\    hlen: u8, has_hdgst: i32, tag: u8, hits: usize, lim: usize
 \\) u32 {
 \\    var nib: u32 = 0;
 \\    if ((c >= 0x30) and (c <= 0x39)) {
 \\        nib = @as(u32, c) -% 0x30;
 \\    } else if ((c >= 0x41) and (c <= 0x46)) {
 \\        nib = (@as(u32, c) -% 0x41) +% 10;
 \\    }
 \\    if ((((hi16 < 0xD800) or (hi16 > 0xDBFF)) or (lo16 < 0xDC00)) or (lo16 > 0xDFFF)) return 0;
 \\    const h_sur: u32 = @as(u32, hi16) -% 0xD800;
 \\    const l_sur: u32 = @as(u32, lo16) -% 0xDC00;
 \\    var i: usize = 0;
 \\    var oct: u32 = 0;
 \\    while (((i < digits.len) and (digits[i] >= '0')) and (digits[i] <= '7')) {
 \\        oct = (oct << 3) | @as(u32, @bitCast((@as(i32, digits[i]) - '0')));
 \\        i +%= 1;
 \\    }
 \\    const diff: u32 = if (a >= b) @as(u32, a) -% @as(u32, b) else @as(u32, b) -% @as(u32, a);
 \\    const sw_v: u32 = switch (@as(i32, c)) {
 \\        '-', '.', '_' => 1,
 \\        else => 0,
 \\    };
 \\    const base: u32 = @as(u32, hlen) +% (if (has_hdgst != 0) @as(u32, 4) else 0);
 \\    const clr: u8 = @truncate(@as(u32, tag) & ~@as(u32, 2));
 \\    const pct: u8 = if (lim > 0) @as(u8, @truncate((hits *% 100) / lim)) else 0;
 \\    return nib ^ h_sur ^ l_sur ^ oct ^ diff ^ sw_v ^ base ^ clr ^ pct;
 \\}
 \\pub fn p58V23SignedHex(ch: u8) i32 {
 \\    if ((ch >= '0') and (ch <= '9')) return (@as(i32, ch) - '0');
 \\    if ((ch >= 'a') and (ch <= 'f')) return ((@as(i32, ch) - 'a') + 10);
 \\    return -@as(i32, 1);
 \\}
;
const r = try canonicalizeDocument(gpa, p66_pos, all_rules, 4);
defer gpa.free(r.source);
if (std.mem.indexOf(u8, r.source, "nib = c -% 0x30;") == null) return error.AssayerV68ProbeP58Fa56aSubWrapFailed;
if (std.mem.indexOf(u8, r.source, "nib = (c -% 0x41) +% 10;") == null) return error.AssayerV68ProbeP58Fa56aSubAddWrapFailed;
if (std.mem.indexOf(u8, r.source, "const h_sur: u32 = hi16 -% 0xD800;") == null) return error.AssayerV68ProbeP58Fa56aDomOrGuardFailed;
if (std.mem.indexOf(u8, r.source, "oct = (oct << 3) | (digits[i] - '0');") == null) return error.AssayerV68ProbeP58Fa56bWhileOctalFailed;
if (std.mem.indexOf(u8, r.source, "const diff: u32 = if (a >= b) a -% b else b -% a;") == null) return error.AssayerV68ProbeP58Fa56cAbsDiffFailed;
if (std.mem.indexOf(u8, r.source, "switch (c) {") == null) return error.AssayerV68ProbeP58Fa56cSwitchFailed;
if (std.mem.indexOf(u8, r.source, "const base: u32 = hlen +% (if (has_hdgst != 0) @as(u32, 4) else 0);") == null) return error.AssayerV68ProbeP58Fa56d2IfPeerFailed;
if (std.mem.indexOf(u8, r.source, "const clr: u8 = @truncate(tag & ~@as(u32, 2));") == null) return error.AssayerV68ProbeP58Fa56d2BitNotPeerFailed;
if (std.mem.indexOf(u8, r.source, "const pct: u8 = if (lim > 0) @truncate((hits *% 100) / lim) else 0;") == null) return error.AssayerV68ProbeP58Fa56d1TruncIfFailed;
if (std.mem.indexOf(u8, r.source, "return (ch - '0');") == null) return error.AssayerV68ProbeP58Fa56aSignedSubFailed;
if (std.mem.indexOf(u8, r.source, "return ((ch - 'a') + 10);") == null) return error.AssayerV68ProbeP58Fa56aSignedSubAddFailed;
const p66_neg =
 \\pub fn trapOneSidedRange(c: u8) u32 {
 \\    if (c >= 0x30) {
 \\        return @as(u32, c) -% 0x30;
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapOverflowingAdd(c: u8) u32 {
 \\    if ((c >= 0x30) and (c <= 0xFF)) {
 \\        return (@as(u32, c) -% 0x30) +% 210;
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapWhileIdxMutatedBeforeUse(digits: []const u8) u32 {
 \\    var i: usize = 0;
 \\    var oct: u32 = 0;
 \\    while (((i < digits.len) and (digits[i] >= '0')) and (digits[i] <= '7')) {
 \\        i +%= 1;
 \\        oct = (oct << 3) | @as(u32, @bitCast((@as(i32, digits[i]) - '0')));
 \\    }
 \\    return oct;
 \\}
 \\pub fn trapAliasStoreBetweenGuardAndUse(p: [*]u8, q: *u8) u32 {
 \\    if ((p[0] >= 0x30) and (p[0] <= 0x39)) {
 \\        q.* = 0;
 \\        return @as(u32, p[0]) -% 0x30;
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapSwitchCaseExceedsU8(c: u8) u32 {
 \\    return switch (@as(i32, c)) {
 \\        0x30, 0x100 => 1,
 \\        else => 0,
 \\    };
 \\}
 \\pub fn trapWrongAbsDiffOrder(a: u8, b: u8) u32 {
 \\    return if (a >= b) @as(u32, b) -% @as(u32, a) else @as(u32, a) -% @as(u32, b);
 \\}
;
const rn = try canonicalizeDocument(gpa, p66_neg, all_rules, 4);
defer gpa.free(rn.source);
try std.testing.expectEqualStrings(p66_neg, rn.source);
if (has_real_audit) try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p67_pos =
 \\pub fn fa57ParamAndTrapFreeNarrowSubexprs(b: u8, b2: u8, s1: u16, s2: u16, acc: *u64, s: []const u8) u32 {
 \\    acc.* = (acc.* *% 257) +% @as(u64, b);
 \\    const adler: u32 = (@as(u32, s2) << 16) | @as(u32, (s1 +% b) % 65521);
 \\    const wrap_sum: u32 = @as(u32, s1) +% @as(u32, s2 +% 1);
 \\    const cond_add: u32 = (adler +% 3) +% @as(u32, if (b > 3) b2 else b);
 \\    const mask_const: u32 = adler & @as(u32, (1 << 16) - 1);
 \\    var i: usize = 0;
 \\    var val: u32 = 0;
 \\    while ((i < s.len) and (s[i] >= '0') and (s[i] <= '9')) : (i += 1) {
 \\        val = (val *% 10) +% @as(u32, s[i] - '0');
 \\    }
 \\    return adler +% wrap_sum +% cond_add +% mask_const +% val;
 \\}
;
const rp = try canonicalizeDocument(gpa, p67_pos, all_rules, 4);
defer gpa.free(rp.source);
if (has_real_audit) try std.testing.expect(rp.final_audit.totalHits() + 6 == rp.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rp.source, "acc.* = (acc.* *% 257) +% b;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "(@as(u32, s2) << 16) | ((s1 +% b) % 65521);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "@as(u32, s1) +% (s2 +% 1);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "(adler +% 3) +% (if (b > 3) b2 else b);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "adler & ((1 << 16) - 1);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "val = (val *% 10) +% (s[i] - '0');") != null);
const p67_neg =
 \\pub const Nk: i32 = 4;
 \\pub fn trapUnguardedSub(s: []const u8, i: usize, val: u32) u32 {
 \\    return (val *% 10) +% @as(u32, s[i] - '0');
 \\}
 \\pub fn trapWhileBodyMutatedIndexBeforeSub(s: []const u8) u32 {
 \\    var i: usize = 0;
 \\    var val: u32 = 0;
 \\    while ((i < s.len) and (s[i] >= '0') and (s[i] <= '9')) {
 \\        i += 1;
 \\        val = (val *% 10) +% @as(u32, s[i] - '0');
 \\    }
 \\    return val;
 \\}
 \\pub fn trapTypedSignedConstDiv(i: u32) u32 {
 \\    return i / @as(u32, Nk);
 \\}
;
const rn = try canonicalizeDocument(gpa, p67_neg, all_rules, 4);
defer gpa.free(rn.source);
try std.testing.expectEqualStrings(p67_neg, rn.source);
if (has_real_audit) try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p68_pos =
 \\pub fn fa58PositiveSuite(x64: u64, prod: i64, log2sz: u8, src: ?[*]const u8, pwc: ?*i32, mw: []u64, cur: u32, delivered: u32, iv_us: u32) u64 {
 \\    const kd6: u64 = x64 << @as(u6, 2 + 3);
 \\    const kd7: u64 = x64 ^ @as(u64, 1 << 40);
 \\    const rnd: i64 = prod + (@as(i64, 1) << (7 - 1));
 \\    const l2: u8 = if (log2sz > 19) 19 else log2sz;
 \\    const smask: u32 = (@as(u32, 1) << @intCast(@as(u32, l2) +% 1)) -% 1;
 \\    var w: u64 = 0;
 \\    if (src) |sp_chk| {
 \\        _ = sp_chk;
 \\        const p = src orelse return 0;
 \\        const b0 = p[0];
 \\        if (pwc) |wp| wp.* = @intCast(b0);
 \\        var i: u8 = 0;
 \\        while (i < 8) : (i +%= 1) {
 \\            w |= @as(u64, p[i]) << @intCast(@as(u32, i) *% 8);
 \\        }
 \\    }
 \\    mw[64 + @as(usize, cur & 1023)] = kd6 ^ kd7;
 \\    const bw: u64 = if (iv_us == 0) 0 else ((@as(u64, delivered) *% 8000000) / @as(u64, iv_us));
 \\    return w +% smask +% @as(u64, @bitCast(rnd)) +% bw;
 \\}
;
const rp = try canonicalizeDocument(gpa, p68_pos, all_rules, 4);
defer gpa.free(rp.source);
if (has_real_audit) try std.testing.expect(rp.final_audit.totalHits() + 8 == rp.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const kd6: u64 = x64 << (2 + 3);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const kd7: u64 = x64 ^ (1 << 40);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const rnd: i64 = prod + (1 << (7 - 1));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "(@as(u32, 1) << @intCast(l2 +% 1)) -% 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "if (pwc) |wp| wp.* = b0;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "<< @intCast(i *% 8);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "mw[64 + (cur & 1023)] = kd6 ^ kd7;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "((@as(u64, delivered) *% 8000000) / iv_us)") != null);
const p68_neg =
 \\pub fn trapShiftGeWidth(x32: u32) u32 {
 \\    return x32 << @as(u6, 16 + 16);
 \\}
 \\pub fn trapUsizeShl40(x_usz: usize) usize {
 \\    return x_usz ^ @as(usize, 1 << 40);
 \\}
 \\pub fn trapUnboundedShiftAddWrap(raw_u8: u8) u32 {
 \\    return (@as(u32, 1) << @intCast(@as(u32, raw_u8) +% 1)) -% 1;
 \\}
 \\pub fn trapOverflowingU8Offset(mw: []u64, raw_u8: u8) u64 {
 \\    return mw[200 + @as(usize, raw_u8 & 63)];
 \\}
;
const rn = try canonicalizeDocument(gpa, p68_neg, all_rules, 4);
defer gpa.free(rn.source);
try std.testing.expectEqualStrings(p68_neg, rn.source);
if (has_real_audit) try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p69_pos =
 \\pub const Pair16 = struct { hi: u16, lo: u16 };
 \\pub fn fa59PositiveSuite(pa: [*]const u8, pb: [*]const u8, i: usize, st: *const Pair16, log2sz: u8, src_opt: ?[*]const u8, x64: u64, phase: u32, exp_phase: u8, se16: u16) i32 {
 \\    const cmp_b: i32 = @as(i32, pa[i]) - @as(i32, pb[i]);
 \\    const diff_s: i32 = @as(i32, st.hi) - @as(i32, st.lo);
 \\    const l2: u8 = @min(log2sz, 19);
 \\    const sh_min: u32 = @as(u32, 1) << @intCast(@as(u32, l2) +% 1);
 \\    var lc5_v: i32 = 0;
 \\    if (src_opt != null) {
 \\        const p_nn = src_opt orelse unreachable;
 \\        lc5_v = @intCast(p_nn[0]);
 \\    }
 \\    const lz: i32 = @intCast(@clz(x64));
 \\    const ph_ok: i32 = if (phase == (@as(u32, exp_phase) & 1)) 1 else 0;
 \\    const exp_e: i32 = @as(i32, se16) & 0x7fff;
 \\    return cmp_b +% diff_s +% @as(i32, @bitCast(sh_min)) +% lc5_v +% lz +% ph_ok +% exp_e;
 \\}
;
const rp = try canonicalizeDocument(gpa, p69_pos, all_rules, 4);
defer gpa.free(rp.source);
if (has_real_audit) try std.testing.expect(rp.final_audit.totalHits() + 7 == rp.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const cmp_b: i32 = @as(i32, pa[i]) - pb[i];") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const diff_s: i32 = @as(i32, st.hi) - st.lo;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const sh_min: u32 = @as(u32, 1) << @intCast(l2 +% 1);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "lc5_v = p_nn[0];") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const lz: i32 = @clz(x64);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "if (phase == (exp_phase & 1)) 1 else 0;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const exp_e: i32 = se16 & 0x7fff;") != null);
const p69_neg =
 \\pub fn mustKeepLE1() u64 {
 \\    return (@as(u64, 0) << 4) -% 1;
 \\}
 \\pub fn mustKeepLE2() u8 {
 \\    return (@as(u8, 128) << 0) +% 200;
 \\}
 \\pub fn mustKeepLE7(a: u32) u64 {
 \\    return (@as(u64, 1) << 40) +% a;
 \\}
 \\pub fn mustKeepLE8(a: u32) u64 {
 \\    return (@as(u64, 1) << 4) +% a;
 \\}
 \\pub fn mustKeepLA12(a: u32) u64 {
 \\    return a | (@as(u64, 1) << 40);
 \\}
 \\pub fn trapMaskExceedsNarrowU8(phase: u32, exp_phase: u8) i32 {
 \\    return if (phase == (@as(u32, exp_phase) & 0x1ff)) 1 else 0;
 \\}
 \\pub fn trapUsizeClzIlp32(x_usz: usize) u7 {
 \\    return @intCast(@clz(x_usz));
 \\}
;
const rn = try canonicalizeDocument(gpa, p69_neg, all_rules, 4);
defer gpa.free(rn.source);
try std.testing.expectEqualStrings(p69_neg, rn.source);
if (has_real_audit) try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p70_pos =
 \\pub const Ring16 = struct { prod: u16, cons: u16, read_pos: u32 };
 \\pub fn fa60PositiveSuite(st: *Ring16, wr: usize, acc_st: i32, ch_st: i32, c: u8, tw: u32, sw: u32, a8: u8, b8: u8, sh: u32, pct: u32, fsc: u32, sec_sz: u32, scnt: u64) u64 {
 \\    const live: u16 = @truncate(@as(u32, @bitCast((@as(i32, st.prod) + @as(i32, st.cons)))) & 0x0FFF);
 \\    const rem12: u16 = @truncate(@as(u32, @bitCast((@as(i32, st.prod) - @as(i32, st.cons)))) & 0x0FFF);
 \\    st.read_pos = @truncate(@as(u64, st.read_pos) +% wr);
 \\    const or_st: i32 = @bitCast((@as(u32, @bitCast(acc_st)) | @as(u32, @bitCast(ch_st))));
 \\    const uu: i32 = @bitCast((@as(u32, @bitCast((@as(i32, c) - ' '))) & 0x3f));
 \\    const d32: i32 = @as(i32, @bitCast(tw)) -% @as(i32, @bitCast(sw));
 \\    const m32: u32 = @as(u32, a8) ^ @as(u32, b8);
 \\    const bsz: u32 = @as(u32, 1) << @as(u5, @truncate(sh & 3));
 \\    const qload: u32 = @truncate(((@as(u64, pct) *% 1000) +% (@as(u64, fsc) / 2)) / fsc);
 \\    const ok_sec: u64 = if ((sec_sz == 0) or (scnt > (~@as(u64, 0) / @as(u64, sec_sz)))) 0 else 1;
 \\    return @as(u64, live) +% rem12 +% st.read_pos +% @as(u32, @bitCast(or_st +% uu +% d32)) +% m32 +% bsz +% qload +% ok_sec;
 \\}
;
const rp = try canonicalizeDocument(gpa, p70_pos, all_rules, 5);
defer gpa.free(rp.source);
if (has_real_audit) try std.testing.expect(rp.final_audit.totalHits() + 21 == rp.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rp.source, "(@as(u32, st.prod) + st.cons) & 0x0FFF") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "@as(u32, @bitCast((@as(i32, st.prod) - st.cons))) & 0x0FFF") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "st.read_pos = @truncate(st.read_pos +% wr);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const or_st: i32 = (acc_st | ch_st);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const uu: i32 = ((@as(i32, c) - ' ') & 0x3f);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const d32: i32 = @bitCast(tw -% sw);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const m32: u32 = a8 ^ b8;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const bsz: u32 = @as(u32, 1) << @truncate(sh & 3);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "((@as(u64, pct) *% 1000) +% (fsc / 2))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "(~@as(u64, 0) / sec_sz)") != null);
const p70_neg =
 \\pub const QP = struct { h: u16, t: u16 };
 \\pub fn mustKeepBareBitCastCB29(q: *const QP) u32 {
 \\    return @bitCast((@as(i32, q.h) - @as(i32, q.t)));
 \\}
 \\pub fn mustKeepDualIdentTruncP49(a: u16, b: u16) u16 {
 \\    return @bitCast(@as(i16, @truncate(@as(i32, a) - @as(i32, b))));
 \\}
 \\pub fn mustKeepIdentU64UsizeP29(bb_v: u32, n_ops: usize) u32 {
 \\    return @truncate((@as(u64, bb_v) +% n_ops) & 0x3FFFF);
 \\}
 \\pub fn trapSignedHighBitMask(x: i32) i32 {
 \\    return @bitCast((@as(u32, @bitCast(x)) & 0x80000000));
 \\}
 \\pub fn trapWideDivisorExceedsNarrow(a8: u8, peer64: u64) u64 {
 \\    return peer64 +% (@as(u64, a8) / 300);
 \\}
 \\pub fn trapUsizeShiftRhsAs(x_usz: usize, sh: u32) usize {
 \\    return x_usz << @as(u5, @truncate(sh));
 \\}
;
const rn = try canonicalizeDocument(gpa, p70_neg, all_rules, 5);
defer gpa.free(rn.source);
try std.testing.expectEqualStrings(p70_neg, rn.source);
if (has_real_audit) try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p71_pos =
 \\pub fn fa61PositiveSuite(idx: i32, seed8: u8, px: i32, x_mask: u32, cfa: u32, roff: i32, ports: [*]const u8, nports: usize, a64: u64, b64: u64, mode_raw: u32, cur_id: u16, bytes: [*]const u8) u64 {
 \\    const low_u: u32 = @as(u32, @bitCast(idx)) & 0x0FFF;
 \\    const beta_u: u32 = (@as(u32, @bitCast(idx)) & 0x0FFF) +% 0x0020;
 \\    const wrap_u: u32 = (@as(u32, @bitCast(idx)) & 0xFF) ^ seed8;
 \\    const x0: i32 = @bitCast((@as(u32, @bitCast(px)) & x_mask));
 \\    const cfa_next: u32 = @bitCast(@as(i32, @bitCast(cfa)) +% roff);
 \\    const lim: usize = if (nports > 4) 4 else nports;
 \\    var word: u32 = 0;
 \\    for (0..lim) |i| {
 \\        const ref = &word;
 \\        ref.* = @truncate(ref.* | (@as(usize, ports[i]) << @intCast(i *% 8)));
 \\        ref.* = @truncate(ref.* ^ (@as(usize, 1) << @intCast(i & 0x1F)));
 \\    }
 \\    const ab: u64 = @as(u64, @as(u32, @truncate(a64))) *% @as(u32, @truncate(b64));
 \\    const div16: u16 = @as(u16, @as(u8, @truncate(mode_raw >> 4))) +% 1;
 \\    const sz_ord: u6 = @as(u6, @as(u4, @truncate(mode_raw))) + 12;
 \\    const next_id: u32 = (@as(u32, cur_id) +% 1) & 0xffff;
 \\    var bset: [4]usize = @splat(0);
 \\    bset[@as(usize, bytes[0]) / (@as(usize, 8) *% @sizeOf(@TypeOf((&bset)[0])))] |= @as(usize, 1) << @intCast(@as(usize, bytes[0]) % (@as(usize, 8) *% @sizeOf(@TypeOf((&bset)[0]))));
 \\    return @as(u64, low_u +% beta_u +% wrap_u +% @as(u32, @bitCast(x0)) +% cfa_next +% word +% next_id) +% ab +% div16 +% sz_ord +% bset[0];
 \\}
;
const rp = try canonicalizeDocument(gpa, p71_pos, all_rules, 5);
defer gpa.free(rp.source);
if (has_real_audit) try std.testing.expect(rp.final_audit.totalHits() + 19 == rp.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const low_u: u32 = @bitCast(idx & 0x0FFF);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const beta_u: u32 = @bitCast((idx & 0x0FFF) +% 0x0020);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const wrap_u: u32 = @bitCast((idx & 0xFF) ^ seed8);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const x0: i32 = (px & @as(i32, @bitCast(x_mask)));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const cfa_next: u32 = (cfa +% @as(u32, @bitCast(roff)));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "ref.* = ref.* | (@as(u32, ports[i]) << @intCast(i *% 8));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "ref.* = ref.* ^ (@as(u32, 1) << @intCast(i & 0x1F));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const ab: u64 = (a64 & 0xffffffff) *% (b64 & 0xffffffff);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const div16: u16 = @truncate(((mode_raw >> 4) & 0xff) +% 1);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const sz_ord: u6 = @as(u6, @truncate(mode_raw & 0xf)) + 12;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const next_id: u32 = (cur_id +% 1) & 0xffff;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "bset[bytes[0] / (@as(usize, 8) *% @sizeOf(@TypeOf((&bset)[0])))] |= @as(usize, 1) << @intCast(bytes[0] % (@as(usize, 8) *% @sizeOf(@TypeOf((&bset)[0]))));") != null);
const p71_neg =
 \\pub fn trapHighBitMaskSinkU32(x: i32) u32 {
 \\    return @as(u32, @bitCast(x)) & 0x80000000;
 \\}
 \\pub fn trapUnsignedDivNotTwosComp(y: i32, d: u32) i32 {
 \\    return @bitCast(@as(u32, @bitCast(y)) / d);
 \\}
 \\pub fn trapUnboundedShiftInTruncU32(w: *u32, i: usize) void {
 \\    w.* = @truncate(w.* ^ (@as(usize, 1) << @intCast(i & 0x3F)));
 \\}
 \\pub fn mustKeepSignedOuterSubwordTruncP40(x: u32) i32 {
 \\    return @as(i32, @as(u8, @truncate(x))) - 1;
 \\}
 \\pub fn trapMaskExceedsNarrowWrap(b8: u8) u32 {
 \\    return (@as(u32, b8) +% 1) & 0x1ff;
 \\}
 \\pub fn mustKeepMaskedWrapUnderNonSinkTruncate(b8: u8, peer32: u32) u32 {
 \\    return @as(u16, @truncate((@as(u32, b8) +% 1) & 0xff)) +% peer32;
 \\}
 \\pub fn trapZeroMulSizeOfDiv(b8: u8) usize {
 \\    return @as(usize, b8) / (@as(usize, 0) *% @sizeOf(usize));
 \\}
;
const rn = try canonicalizeDocument(gpa, p71_neg, all_rules, 5);
defer gpa.free(rn.source);
try std.testing.expectEqualStrings(p71_neg, rn.source);
if (has_real_audit) try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p72_pos =
 \\pub const MuxCtx = struct { crd: u16, pkt_cnt: u32 };
 \\pub fn helperSpace(ch: i32) i32 { return @intFromBool(ch == ' '); }
 \\pub fn fa62PositiveSuite(ctx: ?*MuxCtx, cost: u16, l: [*]const u8, r: [*]const u8, c: i32, flags_raw: u32, vpn_raw: u32, order_raw: u32, pfn64: u64, z: [*]const u8, h: [*]const u8, new_t: i64, total_words: u32, slot_i: u32, blk_ord: [*]const u8, df: f64) i64 {
 \\    if (ctx == null or cost > ctx.?.crd) return 0;
 \\    ctx.?.crd = @bitCast(@as(i16, @truncate(@as(i32, ctx.?.crd) - @as(i32, cost))));
 \\    {
 \\        const ref_tx = &ctx.?.pkt_cnt;
 \\        ref_tx.* +%= 1;
 \\    }
 \\    const dvers: i32 = (@as(i32, @as(u8, @bitCast(@as(i8, @truncate(@as(i32, l[0]) - '0'))))) - @as(u8, @bitCast(@as(i8, @truncate(@as(i32, r[0]) - '0')))));
 \\    const sp_flag: i32 = helperSpace(@as(u8, @bitCast(@as(i8, @truncate(c)))));
 \\    const eop_bit: u64 = @as(u1, @truncate(flags_raw));
 \\    const src_vpn: usize = @as(u6, @truncate(vpn_raw));
 \\    const ord6: u6 = @as(u4, @truncate(order_raw));
 \\    const coal_ok: bool = (@as(u6, @truncate(pfn64)) == 0);
 \\    var k_rem: usize = 256;
 \\    if (@as(usize, @bitCast(@divExact(@as(isize, @bitCast(@intFromPtr(z) -% @intFromPtr(h))), @sizeOf(u8)))) < k_rem) {
 \\        k_rem -%= @bitCast(@divExact(@as(isize, @bitCast(@intFromPtr(z) -% @intFromPtr(h))), @sizeOf(u8)));
 \\    }
 \\    const ptr_sz: i32 = @bitCast(@as(u32, @truncate(@sizeOf([*]u8))));
 \\    var u_bits: u64 = pfn64;
 \\    u_bits &= @as(u64, @bitCast(@as(i64, -1))) / 2;
 \\    u_bits &= @as(u64, @bitCast(@as(i64, -1))) << 32;
 \\    if (new_t < 0 or new_t >= total_words or @as(u32, @intCast(new_t)) == slot_i) return 1;
 \\    var ord_u32: u32 = order_raw & 3;
 \\    while (ord_u32 < 4) : (ord_u32 += 1) {
 \\        if (blk_ord[ord_u32] != @as(u8, @intCast(ord_u32))) break;
 \\    }
 \\    const U64F64 = packed union { _f: f64, _i: u64 };
 \\    const hi_f: u64 = (((U64F64{ ._f = df })._i >> 32) << 32) | @as(u64, 0);
 \\    return @as(i64, dvers + sp_flag + ptr_sz + @intFromBool(coal_ok)) + @as(i64, @bitCast(eop_bit +% @as(u64, @truncate(src_vpn +% k_rem)) +% ord6 +% u_bits +% hi_f));
 \\}
;
const rp = try canonicalizeDocument(gpa, p72_pos, all_rules, 5);
defer gpa.free(rp.source);
if (has_real_audit) try std.testing.expect(rp.final_audit.totalHits() + 45 == rp.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rp.source, "ctx.?.crd = ctx.?.crd - cost;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const dvers: i32 = (((@as(i32, l[0]) - '0') & 0xff) - ((@as(i32, r[0]) - '0') & 0xff));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const sp_flag: i32 = helperSpace((c & 0xff));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const eop_bit: u64 = flags_raw & 0x1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const src_vpn: usize = vpn_raw & 0x3f;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const ord6: u6 = @truncate(order_raw & 0xf);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const coal_ok: bool = ((pfn64 & 0x3f) == 0);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "if ((@intFromPtr(z) -% @intFromPtr(h)) < k_rem)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "k_rem -%= (@intFromPtr(z) -% @intFromPtr(h));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const ptr_sz: i32 = @sizeOf([*]u8);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "u_bits &= 0xffffffffffffffff / 2;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "u_bits &= @as(u64, 0xffffffffffffffff) << 32;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "if (new_t < 0 or new_t >= total_words or new_t == slot_i) return 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "if (blk_ord[ord_u32] != ord_u32) break;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const hi_f: u64 = (((U64F64{ ._f = df })._i >> 32) << 32) | 0;") != null);
const p72_neg =
 \\pub const LoopCtx = struct { crd: u16 };
 \\pub fn trapCharPeerWrapU8(c: i32) bool {
 \\    return ((@as(u8, @bitCast(@as(i8, @truncate(c)))) -% '0') < 10);
 \\}
 \\pub fn trapLoopPostUseAddrTake(ctx: *LoopCtx, cost: u16, n: usize) u16 {
 \\    for (0..n) |_| {
 \\        if (cost <= ctx.crd) {
 \\            ctx.crd = @bitCast(@as(i16, @truncate(@as(i32, ctx.crd) - @as(i32, cost))));
 \\        }
 \\        const alias_p = &ctx.crd;
 \\        alias_p.* = 0;
 \\    }
 \\    return ctx.crd;
 \\}
 \\pub fn trapOutOfRangeSubwordEq(pfn: u64) bool {
 \\    return @as(u6, @truncate(pfn)) == 64;
 \\}
 \\pub fn trapNonUnitDivExact(d: isize) isize {
 \\    return @divExact(d, @sizeOf(u16));
 \\}
 \\pub fn trapMissingNegCheckIntCastCmp(new_t: i64, total_words: u32, i: u32) bool {
 \\    return (new_t >= total_words or @as(u32, @intCast(new_t)) == i);
 \\}
 \\pub fn trapAndChainNotShortCircuitOr(new_t: i64, total_words: u32, i: u32) bool {
 \\    return (new_t < 0 and new_t < total_words and @as(u32, @intCast(new_t)) == i);
 \\}
 \\pub fn trapWhileOutOfU8Range(ord_in: u32, blk: [*]const u8) u32 {
 \\    var ord: u32 = ord_in;
 \\    while (ord < 300) : (ord += 1) {
 \\        if (blk[0] != @as(u8, @intCast(ord))) break;
 \\    }
 \\    return ord;
 \\}
 \\
;
const rn = try canonicalizeDocument(gpa, p72_neg, all_rules, 5);
defer gpa.free(rn.source);
try std.testing.expectEqualStrings(p72_neg, rn.source);
if (has_real_audit) try std.testing.expect(rn.final_audit.totalHits() == rn.initial_audit.totalHits()); } {
const p73_pos =
 \\pub const Shape80 = packed struct { m: u64 = 0, se: u16 = 0 };
 \\pub const LdUnion = union { f: f80, i: Shape80 };
 \\pub fn helperMemset(dst: ?*anyopaque, c: i32, n: usize) ?*anyopaque { _ = c; _ = n; return dst; }
 \\pub fn fa63PositiveSuite(arg_buf: []u8, a32: u32, b32: u32, ca: u8, cb: u8, x64: u64, tl: u16, addr7: u7, arg_x80: f80, rd: i32, rt: u32, dir: i32, delays: []const u8, tc: u8, iw: u8, rem_bits: u8, r_i64: i64, extirq: i32, is_eop: u32) u64 {
 \\    const buf = arg_buf;
 \\    _ = helperMemset(@ptrCast(@alignCast(buf)), 0, buf.len);
 \\    const prod64: u64 = @as(u64, a32) *% @as(u64, b32);
 \\    const d_i32: i32 = @as(i32, ca) - @as(i32, cb);
 \\    const avg32: u32 = (@as(u32, ca) +% @as(u32, cb)) +% 1;
 \\    const xlo: u64 = @as(u32, @truncate(x64));
 \\    const clean_ew: u16 = (tl & 0x3f) +% 2;
 \\    const wdt_tl: u16 = clean_ew +% @as(u7, @truncate(tl)) +% 8;
 \\    const match7: bool = (@as(u7, @truncate(x64)) == addr7);
 \\    var x80 = arg_x80;
 \\    var u80_u: LdUnion = .{ .i = @bitCast(@as(u80, @bitCast(@as(f80, 1.0)))) };
 \\    x80 = @bitCast(@as(u80, @bitCast(u80_u.i)));
 \\    const vf80: f80 = @bitCast(@as(u80, @bitCast(u80_u.i)));
 \\    _ = x80 + vf80;
 \\    const hom_i32: i32 = @as(i32, @bitCast(@as(u32, @bitCast(rd)) & -%(rt ^ @as(u32, @bitCast(dir)))));
 \\    var lo: u8 = delays[0];
 \\    var hi: u8 = delays[0];
 \\    for (1..delays.len) |i| {
 \\        if (delays[i] < lo) lo = delays[i];
 \\        if (delays[i] > hi) hi = delays[i];
 \\    }
 \\    const skew: u8 = @as(u8, @bitCast(@as(i8, @truncate(@as(i32, hi) - @as(i32, lo)))));
 \\    const bit8: u8 = @truncate(@as(u32, 1) << @intCast(tc & 7));
 \\    const way8: u8 = if (iw <= 4) @truncate(@as(u32, 1) << @intCast(iw)) else 4;
 \\    var way3: u8 = 1;
 \\    if ((iw >= 8) and (iw <= 10)) {
 \\        way3 = @truncate(@as(u32, 3) << @intCast(iw -% 8));
 \\    }
 \\    if (rem_bits == 0) return 0;
 \\    if (rem_bits >= 8) return 1;
 \\    const pmask: u8 = @truncate((@as(u32, 0xff) << @intCast(8 -% rem_bits)) & 0xff);
 \\    const mag32: u32 = @intCast(@as(u64, @intCast(r_i64 * r_i64)) >> 15);
 \\    if ((extirq < 0) or (extirq > 63)) return 2;
 \\    const plic: u32 = @as(u32, 1) << @intCast(@as(u32, @bitCast(extirq)) % 32);
 \\    const cmd8: u8 = 0x0A | @as(u8, @intCast(is_eop & 1));
 \\    return prod64 +% xlo +% avg32 +% wdt_tl +% @intFromBool(match7) +% @as(u32, @bitCast(d_i32 +% hom_i32)) +% skew +% bit8 +% way8 +% way3 +% pmask +% mag32 +% plic +% cmd8;
 \\}
;
const rp = try canonicalizeDocument(gpa, p73_pos, all_rules, 5);
defer gpa.free(rp.source);
if (has_real_audit) try std.testing.expect(rp.final_audit.totalHits() < rp.initial_audit.totalHits());
try std.testing.expect(std.mem.indexOf(u8, rp.source, "helperMemset(buf.ptr, 0, buf.len)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const prod64: u64 = @as(u64, a32) *% b32;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const d_i32: i32 = @as(i32, ca) - cb;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const avg32: u32 = (@as(u32, ca) +% cb) +% 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const xlo: u64 = x64 & 0xffffffff;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const wdt_tl: u16 = clean_ew +% (tl & 0x7f) +% 8;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const match7: bool = ((x64 & 0x7f) == addr7);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, ".i = @bitCast(@as(f80, 1.0))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "x80 = @bitCast(u80_u.i);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const vf80: f80 = @bitCast(u80_u.i);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "(rd & @as(i32, @bitCast(-%(rt ^ @as(u32, @bitCast(dir))))))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const skew: u8 = hi - lo;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const bit8: u8 = (@as(u8, 1) << @intCast(tc & 7));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "if (iw <= 4) (@as(u8, 1) << @intCast(iw)) else 4") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "way3 = (@as(u8, 3) << @intCast(iw -% 8));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const pmask: u8 = (@as(u8, 0xff) << @intCast(8 -% rem_bits));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const mag32: u32 = @intCast((r_i64 * r_i64) >> 15);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const plic: u32 = @as(u32, 1) << @intCast(extirq & 31);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp.source, "const cmd8: u8 = @intCast(0x0A | (is_eop & 1));") != null);
const p73_neg =
 \\pub fn trapU32CheckedAddDualIdent(a: u8, b: u8) u32 {
 \\    return @as(u32, a) + @as(u32, b);
 \\}
 \\pub fn trapI32SubUnderTruncate(a: u16, b: u16) u16 {
 \\    return @bitCast(@as(i16, @truncate(@as(i32, a) - @as(i32, b))));
 \\}
 \\pub fn trapMismatchedMinMaxInit(delays: []const u8) u8 {
 \\    var lo: u8 = 200;
 \\    var hi: u8 = 10;
 \\    for (0..delays.len) |i| {
 \\        if (delays[i] < lo) lo = delays[i];
 \\        if (delays[i] > hi) hi = delays[i];
 \\    }
 \\    return @bitCast(@as(i8, @truncate(@as(i32, hi) - @as(i32, lo))));
 \\}
 \\pub fn trapShiftOverflowU8(iw: u8) u8 {
 \\    if (iw <= 8) {
 \\        return @truncate(@as(u32, 1) << @intCast(iw));
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapUnguardedNegBitCastMod(extirq: i32) u32 {
 \\    return @as(u32, 1) << @intCast(@as(u32, @bitCast(extirq)) % 32);
 \\}
 \\pub fn trapConstSliceIntoMutAnyopaque(sl: []const u8) ?*anyopaque {
 \\    return @ptrCast(@alignCast(@constCast(sl.ptr)));
 \\}
 \\
;
const rn30 = try canonicalizeDocument(gpa, p73_neg, all_rules, 5);
defer gpa.free(rn30.source);
try std.testing.expectEqualStrings(p73_neg, rn30.source);
if (has_real_audit) try std.testing.expect(rn30.final_audit.totalHits() == rn30.initial_audit.totalHits()); } {
const p74_pos =
 \\pub const FlitCtx = struct {
 \\    ackd_seq10: u16 = 0,
 \\    replay_depth: u16 = 0,
 \\    ph_cons: u16 = 0,
 \\};
 \\pub fn fa64UsizeNeg(c: bool) usize {
 \\    return if (c) @as(usize, @bitCast(@as(isize, -2))) else @bitCast(@as(isize, -1));
 \\}
 \\pub fn fa64Pos(ctx: ?*FlitCtx, rx_ack: u16, hdr_cnt: u16, phys_addr: u64, sq: i64, n_in: usize, nv: u16, cpda: u8) u64 {
 \\    if (ctx == null) return 0;
 \\    const delta: u16 = rx_ack & 0x03FF;
 \\    if (delta > ctx.?.replay_depth) return @as(u16, @truncate(phys_addr));
 \\    ctx.?.replay_depth = @bitCast(@as(i16, @truncate(@as(i32, ctx.?.replay_depth) - @as(i32, delta))));
 \\    ctx.?.ackd_seq10 = rx_ack & 0x03FF;
 \\    ctx.?.ph_cons = @bitCast(@as(i16, @truncate(@as(i32, ctx.?.ph_cons) + @as(i32, hdr_cnt))));
 \\    const page_off: u32 = @as(u16, @truncate(phys_addr));
 \\    const n: usize = if (n_in > 65536) 65536 else n_in;
 \\    const q: i32 = if (n == 0) 0 else @truncate(@divTrunc(sq, @as(i64, @bitCast(@as(u64, n)))));
 \\    const quor: i32 = @bitCast(((@as(u32, nv) >> 1) +% 1));
 \\    const @"align": u32 = ((cpda & 0x1F) +% 1) << 2;
 \\    return @as(u64, page_off +% @"align") ^ @as(u64, @as(u32, @bitCast(q ^ quor)));
 \\}
 \\
;
const rp31 = try canonicalizeDocument(gpa, p74_pos, all_rules, 5);
defer gpa.free(rp31.source);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "else ~@as(usize, 0);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "~@as(usize, 1)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "ctx.?.replay_depth = ctx.?.replay_depth - delta;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "ctx.?.ph_cons = @truncate(@as(u32, ctx.?.ph_cons) + hdr_cnt);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "return phys_addr & 0xffff;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "const page_off: u32 = @truncate(phys_addr & 0xffff);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "@divTrunc(sq, @as(u32, @truncate(n)))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "const quor: i32 = ((nv >> 1) +% 1);") != null or std.mem.indexOf(u8, rp31.source, "const quor: i32 = (nv >> 1) +% 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp31.source, "const @\"align\": u32 =") != null);
const p74_neg =
 \\pub const OverlapU = union {
 \\    arm_a: u16,
 \\    arm_b: u16,
 \\};
 \\pub fn trapUnionArmWriteClobbersPeer(u: ?*OverlapU, delta: u16) u16 {
 \\    if (u == null or delta > u.?.arm_a) return 0;
 \\    u.?.arm_b = 0;
 \\    return @bitCast(@as(i16, @truncate(@as(i32, u.?.arm_a) - @as(i32, delta))));
 \\}
 \\pub fn trapSlottedLoStepExceedsNeed(lo0: u16, hi0: u16, cells: []const u16) u16 {
 \\    if (hi0 < lo0) return 0;
 \\    var lo: u16 = lo0;
 \\    var hi: u16 = hi0;
 \\    for (0..cells.len) |i| {
 \\        const csz: u16 = (cells[i] & 0x03FF) +% 4;
 \\        const need: u32 = @as(u32, csz) +% 4;
 \\        if (@as(u32, @bitCast((@as(i32, hi) - @as(i32, lo)))) < need) break;
 \\        lo = lo +% 8;
 \\        hi = @bitCast(@as(i16, @truncate(@as(i32, hi) - @as(i32, csz))));
 \\    }
 \\    return @bitCast(@as(i16, @truncate(@as(i32, hi) - @as(i32, lo))));
 \\}
 \\pub fn trapMutatedQuotedVar(cpda: u8) u32 {
 \\    var @"pub": u32 = cpda;
 \\    _ = &@"pub";
 \\    @"pub" +%= 1;
 \\    return @"pub";
 \\}
 \\
;
const rn31 = try canonicalizeDocument(gpa, p74_neg, all_rules, 5);
defer gpa.free(rn31.source);
try std.testing.expectEqualStrings(p74_neg, rn31.source);
if (has_real_audit) try std.testing.expect(rn31.final_audit.totalHits() == rn31.initial_audit.totalHits()); } {
const p75_pos =
 \\pub fn helperTakeSlice(sl: []const u8) u8 {
 \\    return sl[0];
 \\}
 \\pub fn helperTakeU32(v: u32) u32 {
 \\    return v;
 \\}
 \\pub fn fa65Pos(bits64: u64, u32_in: u32, rem_in: i32, hits: usize, lim: usize, st16: u16, x0: i16, x1: i16, l: [*]const u8, dp: usize) u64 {
 \\    const m1: u64 = bits64 & (-%@as(u64, 1) >> 12);
 \\    const m2: u64 = bits64 & (-%@as(u64, 1) / 2);
 \\    var uxi: u32 = u32_in;
 \\    uxi &= -%@as(u32, 1) >> 9;
 \\    var rem: i32 = rem_in;
 \\    rem = @bitCast((@as(u32, @bitCast(rem)) % 4));
 \\    const pct: u32 = helperTakeU32(if (lim > 0) @as(u8, @truncate((hits *% 100) / lim)) else 0);
 \\    const csum: u32 = (uxi ^ @as(u32, @truncate(bits64 >> 12))) *% 0x85EBCA6B;
 \\    const stretch: u16 = st16 +% @as(u4, @truncate(u32_in >> 4));
 \\    const acc64: i64 = (8192 * @as(i64, x0)) + (0 * @as(i64, x1));
 \\    const nul_b: u8 = helperTakeSlice(@as([*]const u8, "")[0..1]);
 \\    const c_b: i32 = l[0];
 \\    const ok_d: u8 = if (!((((@as(u32, @bitCast(c_b)) -% '0') < 10))) and ((@as(u32, @bitCast((@as(i32, l[dp]) - '1'))) < 9))) 1 else 0;
 \\    return m1 ^ m2 ^ pct ^ csum ^ stretch ^ @as(u64, @bitCast(acc64)) ^ nul_b ^ ok_d ^ @as(u32, @bitCast(rem));
 \\}
 \\
;
const rp32 = try canonicalizeDocument(gpa, p75_pos, all_rules, 5);
defer gpa.free(rp32.source);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "bits64 & 0xfffffffffffff;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "bits64 & 0x7fffffffffffffff;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "uxi &= 0x7fffff;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "rem = (rem & 3);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "@truncate(((hits *% 100) / lim) & 0xff)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "@truncate((uxi ^ (bits64 >> 12)) *% 0x85EBCA6B);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "@truncate(st16 +% ((u32_in >> 4) & 15));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "(8192 * @as(i64, x0)) + (0 * x1);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "helperTakeSlice(\"\"[0..1]);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "(c_b >= '0') and (c_b <= '9')") != null);
try std.testing.expect(std.mem.indexOf(u8, rp32.source, "(l[dp] >= '1') and (l[dp] <= '9')") != null);
const p75_neg =
 \\pub fn trapUsizeNegWrapIlp32(u: usize) usize {
 \\    return u & (-%@as(usize, 1) >> 1);
 \\}
 \\pub fn trapZeroShiftNegWrap(u: u64) u64 {
 \\    return u & (-%@as(u64, 1) >> 0);
 \\}
 \\pub fn trapUnitDivNegWrap(u: u64) u64 {
 \\    return u & (-%@as(u64, 1) / 1);
 \\}
 \\pub fn trapNonPow2SignedMod(x: i32) i32 {
 \\    return @bitCast((@as(u32, @bitCast(x)) % 3));
 \\}
 \\pub fn trapNonZeroMulNarrow(x0: i16, x1: i16) i64 {
 \\    return (8192 * @as(i64, x0)) + (2 * @as(i64, x1));
 \\}
 \\pub fn trapOobSentinelSlice() []const u8 {
 \\    return @as([*]const u8, "")[0..2];
 \\}
 \\pub fn trapSignedParamRange(c_in: i32) bool {
 \\    return ((@as(u32, @bitCast(c_in)) -% '0') < 10);
 \\}
 \\pub fn trapOobU8SubBound(b: u8) bool {
 \\    return (@as(u32, @bitCast((@as(i32, b) - '0'))) < 250);
 \\}
 \\
;
const rn32 = try canonicalizeDocument(gpa, p75_neg, all_rules, 5);
defer gpa.free(rn32.source);
try std.testing.expectEqualStrings(p75_neg, rn32.source);
if (has_real_audit) try std.testing.expect(rn32.final_audit.totalHits() == rn32.initial_audit.totalHits()); } {
const p76_pos =
 \\pub fn fa66Pos(bf0_in: u32, v_in: u32, flags: u32, x0: i32, y1: i32, y2: i32, _c: i32, wc: i32, op: i32, len: usize, new_av: u16, ev_idx: u16) u64 {
 \\    const bf0: u32 = (bf0_in & ~(@as(u32, 0x3FFF) << 2)) | ((v_in & 0x3FFF) << 2);
 \\    const fl_clr: u32 = flags & ~(@as(u32, 1) | 2);
 \\    const acc: i64 = ((-4096 * @as(i64, x0)) + (0 * @as(i64, y1))) + (0 * @as(i64, y2));
 \\    const sp_ok: i32 = @intFromBool(((_c == ' ') or ((@as(u32, @bitCast(_c)) -% '\t') < 5)));
 \\    const wc_hi: u8 = if ((@as(u32, @bitCast(wc)) -% 0x20000) < 0x20000) 2 else 0;
 \\    const wc_lo: u8 = if (@as(u32, @bitCast(wc)) < 0xff) 1 else 0;
 \\    const bad_op: u8 = if ((len > (~@as(usize, 0) -% 15)) or (@as(u32, @bitCast(op)) > 15)) 1 else 0;
 \\    const kick_lhs: u16 = @truncate(@as(u32, @bitCast((@as(i32, new_av) - @as(i32, ev_idx)))) -% 1);
 \\    return @as(u64, bf0 ^ fl_clr) ^ @as(u64, @bitCast(acc)) ^ @as(u32, @bitCast(sp_ok)) ^ wc_hi ^ wc_lo ^ bad_op ^ kick_lhs;
 \\}
 \\
;
const rp33 = try canonicalizeDocument(gpa, p76_pos, all_rules, 5);
defer gpa.free(rp33.source);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "(bf0_in & 0xffff0003)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "flags & 0xfffffffc;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "((-4096 * @as(i64, x0)) + (0 * y1)) + (0 * y2);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "((_c >= '\\t') and (_c <= '\\r'))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "((wc >= 0x20000) and (wc <= 0x3ffff))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "(wc >= 0 and wc < 0xff)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "(len > ~@as(usize, 15))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "(op < 0 or op > 15)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp33.source, "@truncate((@as(u32, new_av) + 0xffff) - ev_idx);") != null);
const p76_neg =
 \\pub fn trapUsizeBitNotClear(u: usize) usize {
 \\    return u & ~(@as(usize, 1) << 2);
 \\}
 \\pub fn trapAllZeroMulNoAnchor(y1: i32, y2: i32) i64 {
 \\    return (0 * @as(i64, y1)) + (0 * @as(i64, y2));
 \\}
 \\pub fn trapSignedRangeOverflowI32(c: i32) u8 {
 \\    return if ((@as(u32, @bitCast(c)) -% 0x7ffffffe) < 10) 1 else 0;
 \\}
 \\pub fn trapSignedGtSignBit(c: i32) u8 {
 \\    return if (@as(u32, @bitCast(c)) > 0x80000000) 1 else 0;
 \\}
 \\pub fn trapUsizeSubWrapTooWide(u: usize) bool {
 \\    return u > (~@as(usize, 0) -% 0x100000000);
 \\}
 \\pub fn trapSignedSrcSignedTrunc(s: i32) u16 {
 \\    return @bitCast(@as(i16, @truncate(s)));
 \\}
 \\pub fn trapModSubMinusTwo(a: u16, b: u16) u16 {
 \\    return @truncate(@as(u32, @bitCast((@as(i32, a) - @as(i32, b)))) -% 2);
 \\}
 \\
;
const rn33 = try canonicalizeDocument(gpa, p76_neg, all_rules, 5);
defer gpa.free(rn33.source);
try std.testing.expectEqualStrings(p76_neg, rn33.source);
if (has_real_audit) try std.testing.expect(rn33.final_audit.totalHits() == rn33.initial_audit.totalHits()); } {
const p77_pos =
 \\pub fn fa67Pos(flags_in: u32, reg8_in: u8, bit: u32, c_in: i32) u32 {
 \\    var fl: u32 = flags_in & ~@as(u32, 0x0FFF);
 \\    fl &= ~@as(u32, 1);
 \\    var r8: u8 = reg8_in;
 \\    r8 &= ~@as(u8, 0x80);
 \\    const all1: u32 = ~@as(u32, 0);
 \\    const m_cond: u32 = if ((bit & 1) != 0) ~@as(u32, 0) else 0;
 \\    const is_max: u32 = if (fl == ~@as(u32, 0)) 1 else 0;
 \\    const dig_ok: u32 = if (((@as(u8, @bitCast(@as(i8, @truncate(c_in)))) -% '0') < 10)) 1 else 0;
 \\    const alp_ok: u32 = if ((((@as(u8, @bitCast(@as(i8, @truncate(c_in)))) | 32) -% 'a') < 26)) 2 else 0;
 \\    return fl ^ r8 ^ all1 ^ m_cond ^ is_max ^ dig_ok ^ alp_ok;
 \\}
 \\
;
const rp34 = try canonicalizeDocument(gpa, p77_pos, all_rules, 5);
defer gpa.free(rp34.source);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "flags_in & 0xfffff000;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "fl &= 0xfffffffe;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "r8 &= 0x7f;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "const all1: u32 = 0xffffffff;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "if ((bit & 1) != 0) 0xffffffff else 0;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "if (fl == 0xffffffff) 1 else 0;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "(((c_in & 0xff) >= '0') and ((c_in & 0xff) <= '9'))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp34.source, "((((c_in & 0xff) | 32) >= 'a') and (((c_in & 0xff) | 32) <= 'z'))") != null);
const p77_neg =
 \\pub fn trapTa12ZeroMulNarrowsLeftSubSumI8(a: i8, b: i8, c: i8) i64 {
 \\    return (((0 * @as(i64, a)) + b) + b) + (5 * @as(i64, c));
 \\}
 \\pub fn trapTa13ZeroMulNarrowsLeftSubSumU8(a: u8, b: u8, c: u8) u32 {
 \\    return (((0 * @as(u32, a)) + b) + b) + (7 * @as(u32, c));
 \\}
 \\pub fn trapRightGroupedNarrowSubSumI8(a: i8, b: i8, c: i8) i64 {
 \\    return (5 * @as(i64, c)) + (((0 * @as(i64, a)) + b) + b);
 \\}
 \\pub fn trapMidChainNarrowSubSumI8(a: i8, b: i8, c: i8) i64 {
 \\    return ((b + (0 * @as(i64, a))) + b) + (5 * @as(i64, c));
 \\}
 \\pub fn trapShlBitNotAllOnesU32(c: u32) u32 {
 \\    return ~@as(u32, 0) << @intCast(32 - c);
 \\}
 \\pub fn trapUsizeBitNotClearMask(raw: usize) usize {
 \\    return (raw +% 7) & ~@as(usize, 7);
 \\}
 \\pub fn trapLowByteWrapAroundBound(c: i32) u8 {
 \\    return if (((@as(u8, @bitCast(@as(i8, @truncate(c)))) -% 250) < 10)) 1 else 0;
 \\}
 \\
;
const rn34 = try canonicalizeDocument(gpa, p77_neg, all_rules, 5);
defer gpa.free(rn34.source);
try std.testing.expectEqualStrings(p77_neg, rn34.source);
if (has_real_audit) try std.testing.expect(rn34.final_audit.totalHits() == rn34.initial_audit.totalHits()); } {
const p78_pos =
 \\pub const Err78 = error{OperationFailed};
 \\pub const lut78: [238:0]u8 = @import("std").mem.zeroes([238:0]u8);
 \\pub fn helperTry78(x: u32) Err78!i32 {
 \\    if (x > 99) return error.OperationFailed;
 \\    return @intCast(x);
 \\}
 \\pub fn fa68Pos(addr: u64, pages: u64, bf8: u8, st_ptr: *u32, req: u32, yr: i64, wc: i32, wcs: [*]const i32, idx: i32) i32 {
 \\    const p1: u64 = (addr & ((@as(u64, 1) << 44) -% 1));
 \\    const p2: u32 = if (pages > (~@as(u64, 0) >> 12)) 1 else 0;
 \\    const b8: u8 = bf8 & ~(@as(u8, 3) << 4);
 \\    _ = @atomicRmw(u32, st_ptr, .And, ~@as(u32, 0x80000000), .release);
 \\    const m32: u32 = if (req > (@as(u32, 4096) *% 1024)) 2 else 0;
 \\    const y_ok: u32 = if ((@as(u64, @bitCast(yr)) -% 2) <= 136) 4 else 0;
 \\    const w_ok: u32 = if ((@as(u32, @bitCast(wc)) & 0xfffeffff) < 0xfffe) 8 else 0;
 \\    const nz_ok: u32 = if ((@as(usize, @bitCast(@as(isize, wcs[0]))) != 0) and (@as(usize, @bitCast(@as(isize, idx))) < @sizeOf(@TypeOf(lut78)))) 16 else 0;
 \\    const acc: u32 = @as(u32, @truncate(p1)) ^ p2 ^ b8 ^ m32 ^ y_ok ^ w_ok ^ nz_ok;
 \\    return @as(i32, if (acc != 0) (helperTry78(acc) catch -1) else 0);
 \\}
 \\
;
const rp35 = try canonicalizeDocument(gpa, p78_pos, all_rules, 5);
defer gpa.free(rp35.source);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "(addr & 0xfffffffffff)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "if (pages > 0xfffffffffffff)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "bf8 & 0xcf;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "@atomicRmw(u32, st_ptr, .And, 0x7fffffff, .release);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "if (req > 0x400000)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "if ((yr >= 2) and (yr <= 138))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "if ((wc >= 0) and ((wc & 0x7ffeffff) < 0xfffe))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "(wcs[0] != 0) and ((idx >= 0) and (idx < @sizeOf(@TypeOf(lut78))))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp35.source, "return (if (acc != 0) (helperTry78(acc) catch -1) else 0);") != null);
const p78_neg =
 \\pub fn trapFa68a1UnanchoredConstDecl() u64 {
 \\    const mask48: u64 = ((@as(u64, 1) << 48) -% 1);
 \\    return mask48;
 \\}
 \\pub fn trapFa68b2ClearedSignBitMask(wc: i32) u32 {
 \\    return if ((@as(u32, @bitCast(wc)) & 0x7ffeffff) < 0xfffe) 1 else 0;
 \\}
 \\pub fn trapFa68b2BoundOverflowsI32(wc: i32) u32 {
 \\    return if ((@as(u32, @bitCast(wc)) & 0xfffeffff) < 0x80000000) 1 else 0;
 \\}
 \\pub fn trapFa68b1LeWrapOverflow(yr: i64) u32 {
 \\    return if ((@as(u64, @bitCast(yr)) -% 0x7ffffffffffffffe) <= 10) 1 else 0;
 \\}
 \\pub fn trapFa68b3RuntimeUsizeBound(i: i32, m: usize) u32 {
 \\    return if (@as(usize, @bitCast(@as(isize, i))) < m) 1 else 0;
 \\}
 \\pub fn trapFa68cSentinelNegOne() i32 {
 \\    return (-@as(i32, 1));
 \\}
 \\
;
const rn35 = try canonicalizeDocument(gpa, p78_neg, all_rules, 5);
defer gpa.free(rn35.source);
try std.testing.expectEqualStrings(p78_neg, rn35.source);
if (has_real_audit) try std.testing.expect(rn35.final_audit.totalHits() == rn35.initial_audit.totalHits()); } {
const p79_pos =
 \\pub fn vc1InferredErrRet(flag: u32, ok_val: i32) !i32 {
 \\    if (flag == 99) return error.OutOfRange;
 \\    return @as(i32, if (flag != 0) ok_val else -1);
 \\}
 \\pub fn fa69Pos(u_a: u64, u_b: u64, sz: usize, step_n: u32, ptr_in: [*]u8, h0: i32, h1: i32, j: i32, i: i32, l_rd: isize, seq: u32, rcv_nxt: u32, rcv_wnd: u32, opt_s: ?[*:0]const u8) usize {
 \\    var buf: [*]u8 = ptr_in;
 \\    var rem: usize = sz;
 \\    const local_arr = [_]u8{ 1, 2, 3, 4 };
 \\    if ((u_a > (~@as(u64, 0) -% u_b)) or (rem > (~@as(usize, 0) -% (sz -% 1)))) return 0;
 \\    buf += @as(usize, 2) *% @sizeOf([*]u8);
 \\    rem -%= @as(usize, 2) *% @sizeOf([*]u8);
 \\    const bal_ok: usize = if ((@as(u32, @bitCast((h0 - h1))) +% 1) < 3) 1 else 0;
 \\    const lbl_bad: usize = if ((@as(u32, @bitCast((j - i))) -% 1) > 62) 2 else 0;
 \\    const sz_ok: usize = if ((@as(usize, @bitCast(l_rd)) == @sizeOf(@TypeOf(local_arr))) or (@as(usize, @bitCast(@as(isize, i))) < @sizeOf([16]u8))) 4 else 0;
 \\    const off: i32 = @bitCast((seq -% rcv_nxt));
 \\    if (off < 0) return 0;
 \\    const wnd_ok: usize = if (@as(u32, @bitCast(off)) <= rcv_wnd) 8 else 0;
 \\    const ptr_ok: usize = if (@as(?*const anyopaque, opt_s) != null) 16 else 0;
 \\    const mo_ok: usize = if (step_n < (rem -% @as(usize, 4 *% step_n))) 32 else 0;
 \\    return (@intFromPtr(buf) -% @intFromPtr(ptr_in)) ^ bal_ok ^ lbl_bad ^ sz_ok ^ wnd_ok ^ ptr_ok ^ mo_ok;
 \\}
 \\
;
const rp36 = try canonicalizeDocument(gpa, p79_pos, all_rules, 5);
defer gpa.free(rp36.source);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "return (if (flag != 0) ok_val else -1);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "(u_a > ~u_b)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "(rem > ~(sz -% 1))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "buf += 2 * @sizeOf([*]u8);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "rem -%= 2 * @sizeOf([*]u8);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "if (((h0 - h1) >= -1) and ((h0 - h1) <= 1))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "if (((j - i) < 1) or ((j - i) > 63))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "(l_rd == @sizeOf(@TypeOf(local_arr)))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "((i >= 0) and (i < @sizeOf([16]u8)))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "if (off <= rcv_wnd)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "if (opt_s != null)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp36.source, "(rem -% (4 *% step_n))") != null);
const p79_neg =
 \\pub fn trapFa69a1NarrowPeerInUsizeAllOnes(a: usize, b: u32) bool {
 \\    return a > (~@as(usize, 0) -% b);
 \\}
 \\pub fn trapFa69a2NarrowByteDivSizeof(b0: u8, bset: [4]usize) usize {
 \\    return b0 / (@as(usize, 8) *% @sizeOf(@TypeOf(bset[0])));
 \\}
 \\pub fn trapFa69b1AddWrapOverflowHi(x: i32) u32 {
 \\    return if ((@as(u32, @bitCast(x)) +% 1) < 0x80000002) 1 else 0;
 \\}
 \\pub fn trapFa69b2SubWrapGtOverflowHi(x: i32) u32 {
 \\    return if ((@as(u32, @bitCast(x)) -% 0x7ffffffe) > 10) 1 else 0;
 \\}
 \\pub fn trapFa69b4MutatedSignedAfterGuard(v_in: i32, wnd: u32) u32 {
 \\    var v: i32 = v_in;
 \\    if (v < 0) return 0;
 \\    v -= 1;
 \\    return if (@as(u32, @bitCast(v)) <= wnd) 1 else 0;
 \\}
 \\pub fn trapFa69c2WideMulNeedsU64Width(a: u32, b: u32, c: u32, d: u32) u64 {
 \\    return @as(u64, a -% b) *% (c -% d);
 \\}
 \\
;
const rn36 = try canonicalizeDocument(gpa, p79_neg, all_rules, 5);
defer gpa.free(rn36.source);
try std.testing.expectEqualStrings(p79_neg, rn36.source);
if (has_real_audit) try std.testing.expect(rn36.final_audit.totalHits() == rn36.initial_audit.totalHits()); } {
const p80_pos =
 \\pub const CBAUD80: i32 = 0o010017;
 \\pub const ECHO80: i32 = 0o000010;
 \\pub const ISIG80: i32 = 0o000001;
 \\pub const SmallSock80 = struct {
 \\    fam: u16 = 0,
 \\    port: u16 = 0,
 \\    addr: u32 = 0,
 \\    pad: [8]u8 = @splat(0),
 \\};
 \\pub const HdmCtx80 = struct {
 \\    iw_enc: u8 = 0,
 \\    routed: u64 = 0,
 \\};
 \\fn takeSalen80(n: u32) u32 { return n; }
 \\fn takeFgetsLen80(n: i32) i32 { return n; }
 \\fn takeAnyConst80(p: ?*const anyopaque) usize { return if (p) |q| @intFromPtr(q) else 0; }
 \\pub fn wb1UngroupedSub(h0: i32, h1: i32) bool {
 \\    return if ((@as(u32, @bitCast(h0 - h1)) +% 1) < 3) true else false;
 \\}
 \\pub fn fa70Pos(arg_ctx: ?*HdmCtx80, buf_in: [*]u8, cp_many: [*]const u8, off: usize, ret_in: i32, speed: u32, lflag_in: u32, needle_len: usize, table_len: usize, i_in: i32, j_in: i32) usize {
 \\    var ctx = arg_ctx;
 \\    if (ctx == null) return 0;
 \\    if ((speed & @as(u32, @bitCast((~CBAUD80)))) != 0) return 0;
 \\    if ((needle_len == 0) or (needle_len > 512)) return 0;
 \\    const m: usize = if (needle_len > 512) 512 else needle_len;
 \\    var lflag: u32 = lflag_in;
 \\    lflag &= @bitCast((~(ECHO80 | ISIG80)));
 \\    var pos: [*]u8 = buf_in;
 \\    pos += @as(usize, @bitCast(@as(isize, ret_in)));
 \\    const sin: SmallSock80 = .{};
 \\    var fmt: [100]u8 = undefined;
 \\    _ = &fmt;
 \\    const al_rem: usize = @intFromPtr(pos) & (@sizeOf([*]u8) -% @as(usize, 1));
 \\    const s1: u32 = takeSalen80(@truncate(@sizeOf(@TypeOf(sin))));
 \\    const s2: i32 = takeFgetsLen80(@bitCast(@as(u32, @truncate(@sizeOf(@TypeOf(fmt))))));
 \\    const c1: usize = if (@as(usize, @bitCast(@as(isize, i_in))) < m) 1 else 0;
 \\    const c2: usize = if (@as(usize, @bitCast(@as(isize, if (j_in > 0) j_in else 0))) >= table_len) 2 else 0;
 \\    const c3: usize = if (@as(usize, @bitCast(@as(isize, j_in))) >= needle_len) 4 else 0;
 \\    const ways: u8 = (if (ctx.?.iw_enc <= 4) @truncate(@as(u32, 1) << @intCast(ctx.?.iw_enc)) else 4);
 \\    const p1: usize = takeAnyConst80(@ptrCast(cp_many + off));
 \\    const ref_r = &ctx.?.routed;
 \\    ref_r.* +%= ways;
 \\    return al_rem ^ s1 ^ @as(usize, @intCast(s2)) ^ lflag ^ c1 ^ c2 ^ c3 ^ ways ^ p1;
 \\}
 \\
;
const rp37 = try canonicalizeDocument(gpa, p80_pos, all_rules, 5);
defer gpa.free(rp37.source);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "if ((h0 - h1 >= -1) and (h0 - h1 <= 1))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "if ((speed & 0xffffeff0) != 0)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "lflag &= 0xfffffff6;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "pos += @bitCast(@as(isize, ret_in));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "(@sizeOf([*]u8) - 1)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "takeSalen80(@sizeOf(@TypeOf(sin)))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "takeFgetsLen80(@sizeOf(@TypeOf(fmt)))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "if ((i_in >= 0) and (i_in < m))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "if ((if (j_in > 0) j_in else 0) >= table_len)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "if ((j_in < 0) or (j_in >= needle_len))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "(@as(u8, 1) << @intCast(ctx.?.iw_enc))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp37.source, "takeAnyConst80((cp_many + off))") != null);
const p80_neg =
 \\pub const CBAUD_NEG80: i32 = 0o010017;
 \\pub const HugeStruct80 = struct {
 \\    big: [0x80000000]u8,
 \\};
 \\fn sinkI3280(n: i32) i32 { return n; }
 \\fn sinkAnyConst80(p: ?*const anyopaque) usize { return if (p) |q| @intFromPtr(q) else 0; }
 \\pub fn trapFa70a1UnanchoredReturnBitCastNot() u32 {
 \\    return @bitCast((~CBAUD_NEG80));
 \\}
 \\pub fn trapFa70a1WidthMismatchMask(v64: u64) u64 {
 \\    return v64 & @as(u64, @bitCast(@as(i64, ~CBAUD_NEG80)));
 \\}
 \\pub fn trapFa70a2HugeStructSizeOf(hs: *const HugeStruct80) i32 {
 \\    return sinkI3280(@bitCast(@as(u32, @truncate(@sizeOf(@TypeOf(hs.*))))));
 \\}
 \\pub fn trapFa70a2UnderflowSizeOfSub(u: usize) usize {
 \\    return u & (@sizeOf(u16) -% @as(usize, 4));
 \\}
 \\pub fn trapFa70b1MutatedUsizeAfterGuard(i: i32, n_in: usize) u32 {
 \\    var n: usize = n_in;
 \\    if (n > 512) return 0;
 \\    n +%= 0x80000000;
 \\    return if (@as(usize, @bitCast(@as(isize, i))) < n) 1 else 0;
 \\}
 \\pub fn trapFa70b2NegClampFloor(j: i32, tlen: usize) bool {
 \\    return @as(usize, @bitCast(@as(isize, if (j > -5) j else 0))) >= tlen;
 \\}
 \\pub fn trapFa70c1SentinelManyPtrArith(cp_z: [*:0]const u8, off: usize) usize {
 \\    return sinkAnyConst80(@ptrCast(cp_z + off));
 \\}
 \\
;
const rn37 = try canonicalizeDocument(gpa, p80_neg, all_rules, 5);
defer gpa.free(rn37.source);
try std.testing.expectEqualStrings(p80_neg, rn37.source);
if (has_real_audit) try std.testing.expect(rn37.final_audit.totalHits() == rn37.initial_audit.totalHits()); } {
const p81_pos =
 \\pub const RingCtx81 = struct {
 \\    prod_tail: u16 = 0,
 \\    cons_head: u16 = 0,
 \\};
 \\fn c2zMemcmp81(a: ?*const anyopaque, b: ?*const anyopaque, n: usize) i32 {
 \\    _ = a; _ = b; return if (n == 0) 0 else 1;
 \\}
 \\pub fn fa71Uudec(c: u8) i32 {
 \\    if ((c < ' ') or (c > '`')) return -1;
 \\    return ((@as(i32, c) - ' ') & 0x3f);
 \\}
 \\pub fn fa71Status(c0: u8, c1: u8, c2: u8) u16 {
 \\    if (c0 < '1' or c0 > '5') return 0;
 \\    if (c1 < '0' or c1 > '9' or c2 < '0' or c2 > '9') return 0;
 \\    return @as(u16, c0 - '0') * 100 + @as(u16, c1 - '0') * 10 + (c2 - '0');
 \\}
 \\pub fn fa71Pos(ctx: ?*RingCtx81, buf_in: [*]u8, r_in: i32, w: u32, h: u32, a_seq: u16, b_seq: u16) usize {
 \\    if (ctx == null) return 0;
 \\    var pos: [*]u8 = buf_in;
 \\    pos += @as(usize, @bitCast(@as(isize, r_in)));
 \\    const m_cmp: i32 = c2zMemcmp81(pos, @ptrCast(".dbg"), 4);
 \\    const live: u16 = @bitCast(@as(i16, @truncate(@as(i32, ctx.?.prod_tail) - @as(i32, ctx.?.cons_head))));
 \\    const dist: u16 = @truncate(@as(u32, @bitCast((@as(i32, a_seq) - @as(i32, b_seq)))) & 0x03FF);
 \\    const area: usize = (@as(usize, w) *% @as(usize, h)) *% 4;
 \\    return live ^ @as(usize, @bitCast(@as(isize, m_cmp))) ^ dist ^ area;
 \\}
 \\
;
const rp38 = try canonicalizeDocument(gpa, p81_pos, all_rules, 5);
defer gpa.free(rp38.source);
try std.testing.expect(std.mem.indexOf(u8, rp38.source, "return ((c - ' ') & 0x3f);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp38.source, "@as(u16, c0 - '0') * 100 + (c1 - '0') * 10 + (c2 - '0')") != null);
try std.testing.expect(std.mem.indexOf(u8, rp38.source, "pos += @bitCast(@as(isize, r_in));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp38.source, "c2zMemcmp81(pos, \".dbg\", 4)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp38.source, "@truncate(@as(i32, ctx.?.prod_tail) - ctx.?.cons_head)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp38.source, "((@as(i32, a_seq) - b_seq))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp38.source, "(@as(usize, w) *% h) *% 4") != null);
const p81_neg =
 \\fn sinkMutAny81(p: ?*anyopaque) usize { return if (p) |q| @intFromPtr(q) else 0; }
 \\pub fn trapXa18ManyPtrMinusEqMustKeep(buf_in: [*]u8, r_in: i32) [*]u8 {
 \\    var p: [*]u8 = buf_in;
 \\    p -= @as(usize, @bitCast(@as(isize, r_in)));
 \\    return p;
 \\}
 \\pub fn trapFa71aMutAnyopaqueSink() usize {
 \\    return sinkMutAny81(@ptrCast(@constCast(".dbg")));
 \\}
 \\pub fn trapFa71b1UnguardedLowerAsciiSub(c: u8) i32 {
 \\    if (c > '`') return -1;
 \\    return ((@as(i32, c) - ' ') & 0x3f);
 \\}
 \\pub fn trapFa71b2UnboundedUpperMul(c0: u8, c1: u8) u16 {
 \\    if (c0 < '1' or c0 > '5') return 0;
 \\    if (c1 < '0') return 0;
 \\    return @as(u16, c0 - '0') * 100 + @as(u16, c1 - '0') * 10;
 \\}
 \\pub fn trapFa71cSignedTruncateNoOuterBitCast(a: u16, b: u16) i32 {
 \\    return @as(i16, @truncate(@as(i32, a) - @as(i32, b)));
 \\}
 \\
;
const rn38 = try canonicalizeDocument(gpa, p81_neg, all_rules, 5);
defer gpa.free(rn38.source);
try std.testing.expectEqualStrings(p81_neg, rn38.source);
if (has_real_audit) try std.testing.expect(rn38.final_audit.totalHits() == rn38.initial_audit.totalHits()); } {
const p82_pos =
 \\pub fn fa72Yb7Mask255(c: u8) i64 {
 \\    if (c < ' ') return -1;
 \\    return ((@as(i64, c) - ' ') & 0xff);
 \\}
 \\pub fn fa72aNarrowUintSignedAddBitCast(cur: u16, add_ph: u16, n_tags: usize) u16 {
 \\    const c1: u16 = @truncate(@as(u32, @bitCast((@as(i32, cur) + add_ph))) & 0x0FFF);
 \\    const c2: u16 = @truncate(@as(u32, @bitCast((@as(i32, c1) + @as(u16, @truncate(n_tags))))) & 0xFFFF);
 \\    return c2;
 \\}
 \\pub fn fa72bBoundedSignedTrunc(ux: u64) i32 {
 \\    const e: i32 = @bitCast(@as(u32, @truncate((ux >> 52) & 0x7ff)));
 \\    const sx: i32 = @bitCast(@as(u32, @truncate(ux >> 63)));
 \\    return e + sx;
 \\}
 \\pub fn fa72cBlake2bMixMask(a: u64, b: u64) u64 {
 \\    return (a & 0xffffffff) *% @as(u32, @truncate(b));
 \\}
 \\
;
const rp39 = try canonicalizeDocument(gpa, p82_pos, all_rules, 5);
defer gpa.free(rp39.source);
try std.testing.expect(std.mem.indexOf(u8, rp39.source, "return ((c - ' ') & 0xff);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp39.source, "const c1: u16 = @truncate((@as(u32, cur) + add_ph) & 0x0FFF);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp39.source, "const c2: u16 = @truncate((@as(u32, c1) + @as(u16, @truncate(n_tags))) & 0xFFFF);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp39.source, "const e: i32 = @as(u16, @truncate((ux >> 52) & 0x7ff));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp39.source, "const sx: i32 = @as(u8, @truncate(ux >> 63));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp39.source, "return (a & 0xffffffff) *% (b & 0xffffffff);") != null);
const p82_neg =
 \\pub fn trapFa72aSignedSubMayGoNegMustKeep(a: u16, b: u16) u16 {
 \\    return @truncate(@as(u32, @bitCast((@as(i32, a) - b))) & 0x03FF);
 \\}
 \\pub fn trapFa72aSignedLhsOperandMustKeep(a: i16, b: u16) u16 {
 \\    return @truncate(@as(u32, @bitCast((@as(i32, a) + b))) & 0x0FFF);
 \\}
 \\pub fn trapFa72bUnboundedShiftMustKeep(ux: u64) i32 {
 \\    return @bitCast(@as(u32, @truncate(ux >> 32)));
 \\}
 \\pub fn trapFa72bSignBitMaskMustKeep(ux: u64) i32 {
 \\    return @bitCast(@as(u32, @truncate(ux & 0x80000000)));
 \\}
 \\pub fn trapFa72cWiderPeerThanInnerMustKeep(a: u64, b: u32) u64 {
 \\    return (a & 0xffffffff) *% @as(u16, @truncate(b));
 \\}
 \\
;
const rn39 = try canonicalizeDocument(gpa, p82_neg, all_rules, 5);
defer gpa.free(rn39.source);
try std.testing.expectEqualStrings(p82_neg, rn39.source);
if (has_real_audit) try std.testing.expect(rn39.final_audit.totalHits() == rn39.initial_audit.totalHits()); } {
const p83_pos =
 \\pub const InAddrP83 = struct { s_addr: u32 };
 \\pub fn fa73aFn(wp: *[4]u32, rc: *[4]u32, dest: *InAddrP83) [*]u8 {
 \\ for (0..4) |i| {
 \\  wp[i] = @as(u32, @intCast(i)) * 16;
 \\  rc[i] = (@as(u32, @intCast(i)) + 1) * 4;
 \\ }
 \\ return @ptrCast(@alignCast(dest));
 \\}
 \\pub fn fa73bFn(m: u8, peer32: u32, x32: u32, ux: u64) isize {
 \\ const mdays = [12]u8{ 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
 \\ if ((m < 1) or (m > 12)) return 0;
 \\ const d: u32 = mdays[@as(u32, m) -% 1];
 \\ const mix: u32 = (peer32 ^ @as(u8, @truncate(x32))) ^ (peer32 +% @as(u16, @truncate(x32 >> 4)));
 \\ const e: isize = @bitCast(@as(usize, @truncate(0x7ff & (ux >> 52))));
 \\ return e + @as(isize, @intCast((d ^ mix) & 0x7fff));
 \\}
 \\pub fn fa73cFn(s: []const u8, i: usize, h0: u32) u32 {
 \\ return ((h0 << 5) ^ (h0 >> 27)) ^ (@as(u32, s[i]) +% 0x1EDC01);
 \\}
 \\
;
const rp40 = try canonicalizeDocument(gpa, p83_pos, all_rules, 5);
defer gpa.free(rp40.source);
try std.testing.expect(std.mem.indexOf(u8, rp40.source, "wp[i] = @intCast(i * 16);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp40.source, "rc[i] = @intCast((i + 1) * 4);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp40.source, "return @ptrCast(dest);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp40.source, "const d: u32 = mdays[m - 1];") != null);
try std.testing.expect(std.mem.indexOf(u8, rp40.source, "(peer32 ^ (x32 & 0xff)) ^ (peer32 +% ((x32 >> 4) & 0xffff))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp40.source, "const e: isize = @as(u16, @truncate(0x7ff & (ux >> 52)));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp40.source, "^ (@as(u32, s[i]) + 0x1EDC01);") != null);
const p83_neg =
 \\pub fn trapFa73aOv(wp: *[4]u32) void {
 \\    for (0..4) |i| {
 \\        wp[i] = @as(u32, @intCast(i)) * 0x80000000;
 \\    }
 \\}
 \\pub fn trapFa73aConst(src: *const struct { a: u32 }) [*]u8 {
 \\    return @ptrCast(@alignCast(@constCast(src)));
 \\}
 \\pub fn trapFa73bUng(m: u8) u8 {
 \\    const md = [12]u8{ 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
 \\    if (m > 12) return 0;
 \\    return md[@as(u32, m) -% 1];
 \\}
 \\pub fn trapFa73cOv(b: u8, w32: u32, sb: i8, h: u32, h64: u64) u64 {
 \\    const r1: u32 = h ^ (@as(u32, b) +% 0xFFFFFF01);
 \\    const r2: u64 = h64 ^ (@as(u64, w32) +% 0xFFFFFFFF00000001);
 \\    const r3: i32 = @as(i32, @bitCast(h)) ^ (@as(i32, sb) +% 0x1EDC01);
 \\    return (r1 ^ @as(u32, @bitCast(r3))) ^ r2;
 \\}
 \\
;
const rn40 = try canonicalizeDocument(gpa, p83_neg, all_rules, 5);
defer gpa.free(rn40.source);
try std.testing.expectEqualStrings(p83_neg, rn40.source);
if (has_real_audit) try std.testing.expect(rn40.final_audit.totalHits() == rn40.initial_audit.totalHits()); } {
const p84_pos =
 \\pub const CapRingP84 = struct { q_cap: u16 = 256, max_b: u8 = 64 };
 \\pub fn fa74aFn(q: ?*const CapRingP84, a: []const u32, b: []const u8) i32 {
 \\    const na: usize = a.len;
 \\    const nb: usize = b.len;
 \\    if ((q == null) or (na > q.?.q_cap) or (nb > 200)) return -1;
 \\    const ra: i32 = @bitCast(@as(u32, @truncate(na)));
 \\    const rb: i32 = @bitCast(@as(u32, @truncate(nb)));
 \\    return ra + rb;
 \\}
 \\pub fn fa74bFn(vc: u32, v: u32, lim: u64) u64 {
 \\    const q: u64 = (lim >> 1) +% 1;
 \\    return @as(u64, ((vc >> 1) +% 1) ^ ((v >> 16) *% 19)) ^ q;
 \\}
 \\pub fn fa74cFn(x32: u32, wp: u64, nt: usize, uz: usize, w32: u32) usize {
 \\    const m1: u32 = (x32 & 0x7FFFFFFF) +% 0x1EDC01;
 \\    const m2: u64 = (wp & 0xFFFFFFFF) +% 0x6DE509;
 \\    const m3: usize = (nt & 0x03FF) *% 4;
 \\    const m4: u64 = @as(u64, m1) ^ (0x1000 +% @as(u64, w32));
 \\    const m5: usize = uz ^ @as(u16, @truncate(nt >> 4));
 \\    return m3 ^ m5 ^ @as(usize, @truncate(m2 ^ m4));
 \\}
 \\
;
const rp41 = try canonicalizeDocument(gpa, p84_pos, all_rules, 5);
defer gpa.free(rp41.source);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "const ra: i32 = @as(u16, @truncate(na));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "const rb: i32 = @as(u8, @truncate(nb));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "const q: u64 = (lim >> 1) + 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "((vc >> 1) + 1) ^ ((v >> 16) * 19)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "const m1: u32 = (x32 & 0x7FFFFFFF) + 0x1EDC01;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "const m2: u64 = (wp & 0xFFFFFFFF) + 0x6DE509;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "const m3: usize = (nt & 0x03FF) * 4;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "(0x1000 + @as(u64, w32))") != null);
try std.testing.expect(std.mem.indexOf(u8, rp41.source, "const m5: usize = uz ^ ((nt >> 4) & 0xffff);") != null);
const p84_neg =
 \\pub fn trapFa74aAndGuard(flag: bool, n: usize) i32 {
 \\    if (flag and (n > 100)) return -1;
 \\    return @bitCast(@as(u32, @truncate(n)));
 \\}
 \\pub fn trapFa74aMutVar(arg_n: usize) i32 {
 \\    var n: usize = arg_n;
 \\    if (n > 100) return -1;
 \\    n = 99999;
 \\    return @bitCast(@as(u32, @truncate(n)));
 \\}
 \\pub fn trapFa74aWideBound(n: usize, cap32: u32) i32 {
 \\    if ((n > 65536) or (n > cap32)) return -1;
 \\    return @bitCast(@as(u32, @truncate(n)));
 \\}
 \\pub fn trapFa74bSignedAndTrunc(sx: i32, u: u32, uz: usize, lim: u64) usize {
 \\    const a: i32 = (sx >> 1) +% 0x7FFFFFFF;
 \\    const b: u32 = (u >> 1) *% 3;
 \\    const c: usize = (uz >> 16) *% 0x20000;
 \\    const tr: u32 = @truncate((lim >> 1) +% 1);
 \\    return c +% tr +% b +% @as(u32, @bitCast(a));
 \\}
 \\pub fn trapFa74cMaskOvAndIlp32(addr: u32, b: u32, uz: usize, cur: u64) usize {
 \\    const pg: u32 = (addr & 0xFFFFF000) +% 0x1000;
 \\    const h: u32 = (b & 0x7F) *% 0x85EBCA6B;
 \\    const ilp: usize = (uz & 0xFFFFFFFF) +% 0x6DE509;
 \\    const tr: u32 = @truncate((cur & 0xFFFFFFFF) +% 0x6DE509);
 \\    return ilp ^ (pg +% h +% tr);
 \\}
 \\
;
const rn41 = try canonicalizeDocument(gpa, p84_neg, all_rules, 5);
defer gpa.free(rn41.source);
try std.testing.expectEqualStrings(p84_neg, rn41.source);
if (has_real_audit) try std.testing.expect(rn41.final_audit.totalHits() == rn41.initial_audit.totalHits()); } {
const p85_pos =
 \\pub fn fa75acByteFn(s: [*]const u8) i32 {
 \\    var k: usize = 0;
 \\    while ((s[k] != 0) and (k < 64)) {
 \\        k +%= 1;
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn fa75acU16BoundaryFn(s: [*]const u8) i32 {
 \\    var k: usize = 0;
 \\    while ((s[k] != 0) and (k < 256)) {
 \\        k +%= 1;
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn fa75bAndPolishFn(hart: u32, base: u64, b8: u8, s16: u16, uz: usize) u64 {
 \\    const off: u64 = base +% (@as(u64, hart) *% 8);
 \\    const mix: u32 = (@as(u32, b8) *% 0x01000193) ^ @as(u32, (b8 >> 2) +% 10) ^ @as(u32, (s16 >> 8) *% 100);
 \\    const cm: usize = 16 +% (uz & 0xFF);
 \\    return off ^ mix ^ @as(u64, cm);
 \\}
 \\
;
const rp42 = try canonicalizeDocument(gpa, p85_pos, all_rules, 5);
defer gpa.free(rp42.source);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "return @as(u8, @truncate(k));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "return @as(u16, @truncate(k));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "+%=") == null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "k += 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "base +% (@as(u64, hart) * 8)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "(@as(u32, b8) * 0x01000193)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "(b8 >> 2) + 10") != null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "(s16 >> 8) * 100") != null);
try std.testing.expect(std.mem.indexOf(u8, rp42.source, "const cm: usize = 16 + (uz & 0xFF);") != null);
const p85_neg =
 \\pub fn trapFa75acOrCond(s: [*]const u8) i32 {
 \\    var k: usize = 0;
 \\    while ((s[k] != 0) or (k < 64)) {
 \\        k +%= 1;
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn trapFa75aStep2(s: [*]const u8) i32 {
 \\    var k: usize = 0;
 \\    while ((s[k] != 0) and (k < 65535)) {
 \\        k +%= 2;
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn trapFa75acIlp32Cap(s: [*]const u8) usize {
 \\    var k: usize = 0;
 \\    while ((s[k] != 0) and (k <= 0xFFFF_FFFF)) {
 \\        k +%= 1;
 \\    }
 \\    return k;
 \\}
 \\pub fn trapFa75aNonZeroInit(s: [*]const u8) i32 {
 \\    var k: usize = 70000;
 \\    while ((s[k] != 0) and (k < 64)) {
 \\        k += 1;
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn trapFa75bOvIlp32AndU8Mask(ports: u16, w32: u32, vhl: u8) usize {
 \\    const a: u32 = @as(u32, ports) *% 0x01000193;
 \\    const b: usize = @as(usize, w32) *% 2;
 \\    const c: u8 = (vhl & 15) *% 4;
 \\    return b ^ (a +% c);
 \\}
 \\
;
const rn42 = try canonicalizeDocument(gpa, p85_neg, all_rules, 5);
defer gpa.free(rn42.source);
try std.testing.expectEqualStrings(p85_neg, rn42.source);
if (has_real_audit) try std.testing.expect(rn42.final_audit.totalHits() == rn42.initial_audit.totalHits()); } {
const p86_pos_hk26 =
 \\pub fn hk26SiblingLabeledSwitchNotHoldingInc(s: [*]const u8, mode: u8, out_acc: *u32) i32 {
 \\    var acc: u32 = 0;
 \\    var k: usize = 0;
 \\    while ((s[k] != 0) and (k < 64)) {
 \\        sw: switch (mode) {
 \\            0 => continue :sw 1,
 \\            else => {
 \\                acc ^= 1;
 \\            },
 \\        }
 \\        k +%= 1;
 \\    }
 \\    out_acc.* = acc;
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\
;
const rp43 = try canonicalizeDocument(gpa, p86_pos_hk26, all_rules, 5);
defer gpa.free(rp43.source);
try std.testing.expect(std.mem.indexOf(u8, rp43.source, "k += 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp43.source, "return @as(u8, @truncate(k));") != null);
const p86_neg_labeled_sw =
 \\pub fn hk18Q1LabeledSwitchLoop(arg_n: u32) i32 {
 \\    var n: u32 = arg_n;
 \\    var k: usize = 0;
 \\    while ((n != 7) and (k < 64)) {
 \\        sw: switch (n) {
 \\            7 => break,
 \\            else => {
 \\                k +%= 1;
 \\                if (k < 1000) continue :sw n;
 \\                n = 7;
 \\            },
 \\        }
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn hk27LabeledSwitchInsideIf(arg_n: u32) i32 {
 \\    var n: u32 = arg_n;
 \\    var k: usize = 0;
 \\    while ((n != 7) and (k < 64)) {
 \\        if (n != 3) {
 \\            sw: switch (n) {
 \\                else => {
 \\                    k +%= 1;
 \\                    if (k < 1000) continue :sw n;
 \\                    n = 7;
 \\                },
 \\            }
 \\        } else {
 \\            n = 7;
 \\        }
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn hk28InnerUnlabeledInsideOuterLabeledSwitch(arg_n: u32, m: u8) i32 {
 \\    var n: u32 = arg_n;
 \\    var k: usize = 0;
 \\    while ((n != 7) and (k < 64)) {
 \\        sw: switch (n) {
 \\            else => {
 \\                switch (m) {
 \\                    0 => {
 \\                        k +%= 1;
 \\                    },
 \\                    else => {},
 \\                }
 \\                if ((m == 0) and (k < 1000)) continue :sw n;
 \\                n = 7;
 \\            },
 \\        }
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn hl19Q2LabeledSwitchU8Wrap(arg_n: u32) u8 {
 \\    var n: u32 = arg_n;
 \\    var k: u8 = 0;
 \\    while ((n != 7) and (k < 200)) {
 \\        sw: switch (n) {
 \\            else => {
 \\                k +%= 1;
 \\                if (k != 0) continue :sw n;
 \\                n = 7;
 \\            },
 \\        }
 \\    }
 \\    return k;
 \\}
 \\
;
const rn43 = try canonicalizeDocument(gpa, p86_neg_labeled_sw, all_rules, 5);
defer gpa.free(rn43.source);
try std.testing.expectEqualStrings(p86_neg_labeled_sw, rn43.source);
if (has_real_audit) try std.testing.expect(rn43.final_audit.totalHits() == rn43.initial_audit.totalHits()); } {
const p87_pos =
 \\pub fn hp2SwitchCondInc(s: [*]const u8, mode: u8) i32 {
 \\    var k: usize = 0;
 \\    while ((s[k] != 0) and (k < 64)) {
 \\        sw: switch (blk: {
 \\            k +%= 1;
 \\            break :blk mode;
 \\        }) {
 \\            0 => continue :sw 1,
 \\            else => {},
 \\        }
 \\    }
 \\    return @bitCast(@as(u32, @truncate(k)));
 \\}
 \\pub fn fa76ForBoundedCnt(xs: ?[]const u32, cap16: u16) i32 {
 \\    const p: ?[*]const u32 = if (xs) |__s| __s.ptr else null;
 \\    const n: usize = if (xs) |__s| __s.len else 0;
 \\    if ((p == null) or (n > cap16)) return -1;
 \\    var cnt: usize = 0;
 \\    {
 \\        for (0..n) |i| {
 \\            if ((p.?[i] & 1) != 0) {
 \\                cnt +%= 1;
 \\            }
 \\        }
 \\    }
 \\    return @bitCast(@as(u32, @truncate(cnt)));
 \\}
 \\pub fn fa76cGuardedDec(s: []const u8) usize {
 \\    var n: usize = s.len;
 \\    if ((n >= 1) and (s[n -% 1] == '=')) {
 \\        n -%= 1;
 \\    }
 \\    while ((n > 0) and (s[n -% 1] == ' ')) {
 \\        n -%= 1;
 \\    }
 \\    return n;
 \\}
 \\
;
const rp44 = try canonicalizeDocument(gpa, p87_pos, all_rules, 5);
defer gpa.free(rp44.source);
try std.testing.expect(std.mem.indexOf(u8, rp44.source, "+%=") == null);
try std.testing.expect(std.mem.indexOf(u8, rp44.source, "-%=") == null);
try std.testing.expect(std.mem.indexOf(u8, rp44.source, "return @as(u8, @truncate(k));") != null);
try std.testing.expect(std.mem.indexOf(u8, rp44.source, "return @as(u16, @truncate(cnt));") != null);
const p87_neg =
 \\pub fn negUnguardedU32OverUsizeFor(xs: []const u8) u32 {
 \\    var cnt: u32 = 0;
 \\    for (0..xs.len) |i| {
 \\        if (xs[i] != 0) {
 \\            cnt +%= 1;
 \\        }
 \\    }
 \\    return cnt;
 \\}
 \\pub fn negLabeledSwInFor(xs: []const u8, arg_m: u8) usize {
 \\    var m: u8 = arg_m;
 \\    var cnt: usize = 0;
 \\    for (0..xs.len) |_| {
 \\        sw: switch (m) {
 \\            0 => {
 \\                cnt +%= 1;
 \\                m = 1;
 \\                continue :sw m;
 \\            },
 \\            else => {},
 \\        }
 \\    }
 \\    return cnt;
 \\}
 \\pub fn negDecTraps(arg_n: u32, flag: bool) u32 {
 \\    var n: u32 = arg_n;
 \\    if ((n > 0) and blk: {
 \\        n = 0;
 \\        break :blk true;
 \\    }) {
 \\        n -%= 1;
 \\    }
 \\    if (n > -1) {
 \\        n -%= 1;
 \\    }
 \\    if (n >= 0) {
 \\        n -%= 1;
 \\    }
 \\    if ((n > 0) or flag) {
 \\        n -%= 1;
 \\    }
 \\    if (n > 0) {} else {
 \\        n -%= 1;
 \\    }
 \\    return n;
 \\}
 \\
;
const rn44 = try canonicalizeDocument(gpa, p87_neg, all_rules, 5);
defer gpa.free(rn44.source);
try std.testing.expectEqualStrings(p87_neg, rn44.source);
if (has_real_audit) try std.testing.expect(rn44.final_audit.totalHits() == rn44.initial_audit.totalHits()); } {
const p88_pos =
 \\pub fn hqBareIfStepAndFa77a(xs: []const u8, cap16: u16) usize {
 \\    var cnt: u32 = 0;
 \\    for (0..cap16) |k| {
 \\        if ((k & 1) == 0) cnt +%= 1;
 \\    }
 \\    var i: usize = 0;
 \\    while ((i < xs.len) and (xs[i] != 0)) {
 \\        i +%= 1;
 \\    }
 \\    if (i > 0) i -%= 1;
 \\    return i ^ @as(usize, cnt);
 \\}
 \\pub fn fa77bAndFa77cPos(pn: u64, top0: u64, dst_cap: usize, cur: usize, req: usize, hdr: [*]u8, n_lbl: usize) u64 {
 \\    if (n_lbl > 64) return 0;
 \\    if ((cur >= dst_cap) or (req >= (dst_cap -% cur))) return 0;
 \\    for (0..n_lbl) |i| {
 \\        const scaled: usize = i *% 3;
 \\        hdr[9 +% i] = @truncate(scaled);
 \\    }
 \\    var top: u64 = top0;
 \\    var acc: u64 = 0;
 \\    if (pn > top) {
 \\        const diff: u64 = pn -% top;
 \\        top = pn;
 \\        acc = diff;
 \\    } else {
 \\        const back: u64 = top -% pn;
 \\        acc = back;
 \\    }
 \\    return acc ^ top;
 \\}
 \\
;
const rp45 = try canonicalizeDocument(gpa, p88_pos, all_rules, 5);
defer gpa.free(rp45.source);
try std.testing.expect(std.mem.indexOf(u8, rp45.source, "+%=") == null);
try std.testing.expect(std.mem.indexOf(u8, rp45.source, "-%=") == null);
try std.testing.expect(std.mem.indexOf(u8, rp45.source, "dst_cap - cur") != null);
try std.testing.expect(std.mem.indexOf(u8, rp45.source, "pn - top") != null);
try std.testing.expect(std.mem.indexOf(u8, rp45.source, "top - pn") != null);
try std.testing.expect(std.mem.indexOf(u8, rp45.source, "i * 3") != null);
try std.testing.expect(std.mem.indexOf(u8, rp45.source, "hdr[9 + i]") != null);
const p88_neg =
 \\pub fn negFa77aWiderBoundAndWrapLhs(n_uz: usize, n64: u64, out_uz: *usize) u32 {
 \\    var c32: u32 = 0;
 \\    while (c32 < n_uz) {
 \\        c32 +%= 1;
 \\    }
 \\    var uz: usize = 0;
 \\    while (uz < n64) {
 \\        uz +%= 1;
 \\    }
 \\    var w: usize = 0;
 \\    while ((w +% 2) < n_uz) {
 \\        w +%= 1;
 \\    }
 \\    out_uz.* = uz ^ w;
 \\    return c32;
 \\}
 \\pub fn negFa77bMutBeforeSubAndAndGuard(a0: u64, b0: u64, flag: bool) u64 {
 \\    var a: u64 = a0;
 \\    var b: u64 = b0;
 \\    if (a > b) {
 \\        b = a +% 5;
 \\        return a -% b;
 \\    }
 \\    if (flag and (a < b)) return 0;
 \\    return a -% b;
 \\}
 \\
;
const rn45 = try canonicalizeDocument(gpa, p88_neg, all_rules, 5);
defer gpa.free(rn45.source);
try std.testing.expectEqualStrings(p88_neg, rn45.source);
if (has_real_audit) try std.testing.expect(rn45.final_audit.totalHits() == rn45.initial_audit.totalHits()); } {
const p89_pos =
 \\pub fn fa78ShortCircuitAndTernaryAndForOne(s: []const u8, a: u32, b: u32, align_pow2: usize) usize {
 \\    var n: usize = s.len;
 \\    while ((n > 0) and ((s[n -% 1] == '\n') or (s[n -% 1] == '\r'))) {
 \\        n -= 1;
 \\    }
 \\    var d: u32 = 0;
 \\    if (a == 0) {
 \\        d = b;
 \\    } else {
 \\        d = a -% 1;
 \\    }
 \\    const al: usize = if ((align_pow2 == 0) or ((align_pow2 & (align_pow2 -% 1)) != 0)) 16 else align_pow2;
 \\    var acc: usize = al ^ @as(usize, d);
 \\    for (1..n) |k| {
 \\        acc ^= s[k -% 1];
 \\    }
 \\    return acc;
 \\}
 \\pub fn fa78BoundedLocalArithAndAssignSub(src: []const u8, out: [*]u8, upper0: u32, need: u32) u32 {
 \\    var i: usize = 0;
 \\    while (i < 4) : (i +%= 1) {
 \\        out[i +% 12] = @truncate(i *% 8);
 \\    }
 \\    var j: usize = 0;
 \\    while ((j < src.len) and (src[j] != 0)) {
 \\        if ((j + 1) == src.len) break;
 \\        j += 1;
 \\    }
 \\    var upper: u32 = upper0;
 \\    if (upper > 0x80) {
 \\        upper -%= 0x10;
 \\    }
 \\    if (upper >= need) {
 \\        upper -%= need;
 \\    }
 \\    return upper ^ @as(u32, @truncate(j));
 \\}
 \\
;
const rp46 = try canonicalizeDocument(gpa, p89_pos, all_rules, 5);
defer gpa.free(rp46.source);
try std.testing.expect(std.mem.indexOf(u8, rp46.source, "s[n - 1]") != null);
try std.testing.expect(std.mem.indexOf(u8, rp46.source, "d = a - 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp46.source, "align_pow2 - 1") != null);
try std.testing.expect(std.mem.indexOf(u8, rp46.source, "s[k - 1]") != null);
try std.testing.expect(std.mem.indexOf(u8, rp46.source, "out[i + 12]") != null);
try std.testing.expect(std.mem.indexOf(u8, rp46.source, "-%=") == null);
const p89_neg =
 \\pub fn negFa78LhsAndElseWrongDir(s: [*]const u8, n0: usize, a: u32, b: u32, flag: bool, out_uz: *usize) u32 {
 \\    var n: usize = n0;
 \\    if ((s[n -% 1] == 0) and (n > 0)) return 1;
 \\    if ((flag and (n == 0)) or (s[n -% 1] == 0)) return 2;
 \\    var bad_else: usize = 0;
 \\    if (n > 0) {
 \\        bad_else = n;
 \\    } else {
 \\        bad_else = n -% 1;
 \\    }
 \\    var up: u32 = a;
 \\    if (up > 0x08) {
 \\        up -%= 0x10;
 \\    }
 \\    while (up >= b) {
 \\        up -%= b;
 \\        up -%= b;
 \\    }
 \\    out_uz.* = bad_else;
 \\    return up;
 \\}
 \\
;
const rn46 = try canonicalizeDocument(gpa, p89_neg, all_rules, 5);
defer gpa.free(rn46.source);
try std.testing.expectEqualStrings(p89_neg, rn46.source);
if (has_real_audit) try std.testing.expect(rn46.final_audit.totalHits() == rn46.initial_audit.totalHits()); } {
const p90_pos =
 \\pub fn fa79RangeArithAndInductiveMaskAndSub(r: u8, g: u8, b: u8, sge: []const u32, out_m: *[64]u32) u32 {
 \\    const acc: u32 = (((77 *% @as(u32, r)) +% (150 *% @as(u32, g))) +% (29 *% @as(u32, b))) +% 128;
 \\    var ovf: u32 = 0;
 \\    for (0..8) |k| {
 \\        const sh: usize = (7 -% k) *% 8;
 \\        const len_b: u32 = sge[k] & 0x3FFFFFFF;
 \\        ovf = (ovf +% 1) & 0x3FFFFFFF;
 \\        out_m[k] = (len_b +% 0x0FFF) ^ @as(u32, @intCast(sh)) ^ (acc +% 0);
 \\    }
 \\    var i: u32 = 0;
 \\    var j: u32 = 0;
 \\    while (i < 16) : ({
 \\        i +%= 1;
 \\        j +%= 4;
 \\    }) {
 \\        out_m[i] ^= j;
 \\    }
 \\    while (i < 64) : (i +%= 1) {
 \\        out_m[i] = out_m[i -% 2] ^ out_m[i -% 16];
 \\    }
 \\    return acc ^ ovf;
 \\}
 \\
;
const rp47 = try canonicalizeDocument(gpa, p90_pos, all_rules, 3);
defer gpa.free(rp47.source);
try std.testing.expect(std.mem.indexOf(u8, rp47.source, "*%") == null);
try std.testing.expect(std.mem.indexOf(u8, rp47.source, " +% ") == null);
try std.testing.expect(std.mem.indexOf(u8, rp47.source, "-%") == null);
try std.testing.expect(std.mem.indexOf(u8, rp47.source, "i += 1;") != null);
const p90_neg =
 \\pub const Ctx90 = struct { drop_tally: u32 };
 \\pub fn negFa79StructFieldMaskAndWrapMono(ctx: *Ctx90, wp: u32, bwd: u32, out_arr: *[64]u32) u32 {
 \\    ctx.drop_tally = (ctx.drop_tally +% 1) & 0x3FFFFFFF;
 \\    const bad32: u32 = (wp & 0xFFFFFFFF) +% 0x6DE509;
 \\    const neg0: u32 = 0 -% bwd;
 \\    var ovf_bad: u32 = 0xFFFFFFFF;
 \\    ovf_bad = (ovf_bad +% 1) & 0x3FFFFFFF;
 \\    var i: u32 = 4;
 \\    while (i < 0xFFFFFFFF) : (i +%= 2) {
 \\        out_arr[0] ^= i -% 4;
 \\        break;
 \\    }
 \\    return ctx.drop_tally ^ bad32 ^ neg0 ^ ovf_bad;
 \\}
 \\
;
const rn47 = try canonicalizeDocument(gpa, p90_neg, all_rules, 3);
defer gpa.free(rn47.source);
try std.testing.expectEqualStrings(p90_neg, rn47.source);
if (has_real_audit) try std.testing.expect(rn47.final_audit.totalHits() == rn47.initial_audit.totalHits()); } {
const p91_e1_d1_neg =
 \\pub fn ik8MinLitVarDecl(x: u32) u32 {
 \\    const z: u32 = @min(x, 100) *% 3;
 \\    return z;
 \\}
 \\pub fn ik9MinLitReturn(x: u32) u32 {
 \\    return @min(x, 100) *% 3;
 \\}
 \\pub fn ik45UntypedConstMin(x: u32) u32 {
 \\    const y = @min(x, 100);
 \\    const z: u32 = y *% 3;
 \\    const c: u32 = 100;
 \\    const y2 = @min(x, c);
 \\    const z2: u32 = y2 *% 3;
 \\    const y3 = @min(x, @as(u32, 100));
 \\    const z3: u32 = y3 *% 3;
 \\    return z ^ z2 ^ z3;
 \\}
 \\pub fn ik75MinU16Narrow(x: u32) u32 {
 \\    const z: u32 = @min(x, 0xFFFF) *% 3;
 \\    return z;
 \\}
 \\pub fn bareLitU8OverflowNeg() u8 {
 \\    const z: u8 = 100 *% 3;
 \\    return z;
 \\}
 \\
;
const rn48_e1 = try canonicalizeDocument(gpa, p91_e1_d1_neg, all_rules, 5);
defer gpa.free(rn48_e1.source);
try std.testing.expectEqualStrings(p91_e1_d1_neg, rn48_e1.source);
if (has_real_audit) try std.testing.expect(rn48_e1.final_audit.totalHits() == rn48_e1.initial_audit.totalHits());
const p91_e2_d2_neg =
 \\pub fn in1WriteBetweenDeclAndBlock(n: u32) u32 {
 \\    var i: u32 = 5;
 \\    i = n & 0xFF;
 \\    var acc: u32 = 0;
 \\    {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\    }
 \\    return acc;
 \\}
 \\pub fn in2EnclosingForLoopReset() u32 {
 \\    var i: u32 = 5;
 \\    var acc: u32 = 0;
 \\    for (0..2) |_| {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\        i = 0;
 \\    }
 \\    return acc;
 \\}
 \\pub fn in3CondResetBetweenDeclAndBlock(c: bool) u32 {
 \\    var i: u32 = 5;
 \\    if (c) {
 \\        i = 0;
 \\    }
 \\    var acc: u32 = 0;
 \\    {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\    }
 \\    return acc;
 \\}
 \\pub fn in15BlockResetBetweenDeclAndBlock() u32 {
 \\    var i: u32 = 5;
 \\    {
 \\        i = 0;
 \\    }
 \\    var acc: u32 = 0;
 \\    {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\    }
 \\    return acc;
 \\}
 \\pub fn in16EnclosingWhileLoopReset(rounds: u32) u32 {
 \\    var i: u32 = 5;
 \\    var acc: u32 = 0;
 \\    var r: u32 = 0;
 \\    while ((r < rounds) and (r < 8)) : (r += 1) {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\        i = 1;
 \\    }
 \\    return acc;
 \\}
 \\pub fn in34RepeatingLabeledSwitchProng() u32 {
 \\    var i: u32 = 5;
 \\    var acc: u32 = 0;
 \\    sw: switch (@as(u8, 0)) {
 \\        0 => {
 \\            while (i < 10) : (i += 1) {
 \\                acc ^= i -% 3;
 \\            }
 \\            i = 0;
 \\            continue :sw 1;
 \\        },
 \\        1 => {
 \\            while (i < 10) : (i += 1) {
 \\                acc ^= i -% 3;
 \\            }
 \\        },
 \\        else => {},
 \\    }
 \\    return acc;
 \\}
 \\
;
const rn48_e2 = try canonicalizeDocument(gpa, p91_e2_d2_neg, all_rules, 5);
defer gpa.free(rn48_e2.source);
try std.testing.expectEqualStrings(p91_e2_d2_neg, rn48_e2.source);
if (has_real_audit) try std.testing.expect(rn48_e2.final_audit.totalHits() == rn48_e2.initial_audit.totalHits());
const p91_pos_dom =
 \\pub fn fa79DomOuterInitIfNoLoop(cond: bool, out: *[16]u32) u32 {
 \\    const kbps: u32 = 1000 *% 1000;
 \\    var i: u32 = 5;
 \\    if (cond) {
 \\        while (i < 10) : (i +%= 1) {
 \\            out[i] = out[i -% 3];
 \\        }
 \\    }
 \\    return kbps;
 \\}
 \\
;
const rp48 = try canonicalizeDocument(gpa, p91_pos_dom, all_rules, 3);
defer gpa.free(rp48.source);
try std.testing.expect(std.mem.indexOf(u8, rp48.source, "1000 * 1000") != null);
try std.testing.expect(std.mem.indexOf(u8, rp48.source, "out[i - 3]") != null); } {
const p92_pos =
 \\pub const Nk92: i32 = 4;
 \\pub fn fa80PosSuite(x: u32, a: u32, b: u32, x64: u64, lgwin: u32, cond: bool, out: *[32]u32) u128 {
 \\    const io4_v: u32 = @as(u32, @min(x, 100)) *% 3;
 \\    const hm5_v: u128 = @as(u128, x64) *% 2;
 \\    const abs_d: u32 = if (a >= b) a -% b else b -% a;
 \\    const shr_s: u32 = x -% ((x >> 1) & 0x55555555);
 \\    const stride: u32 = (x & 0x7C) | 8;
 \\    const dlen: u32 = (a & 0x3FFFF) + 0x48;
 \\    const al_p: u32 = ((dlen +% stride) -% 1) & ~(stride -% 1);
 \\    const xh: u32 = ((a & 0x3FFFFFFF) ^ 0x2BC405) +% 0x9E3779B9;
 \\    var sh_r: usize = 0;
 \\    if ((lgwin >= 10) and (lgwin <= 24)) {
 \\        sh_r = (@as(usize, 1) << @intCast(lgwin)) +% 16;
 \\    }
 \\    var m: u32 = 5;
 \\    if (cond) {
 \\        m = 0;
 \\    } else {
 \\        while (m < 10) : (m += 1) {
 \\            out[m] = out[m -% 3];
 \\        }
 \\    }
 \\    var i: u32 = Nk92;
 \\    var k: u32 = 0;
 \\    while (i < (4 * 11)) : (i +%= 1) {
 \\        k = (i -% Nk92) *% 4;
 \\        out[0] ^= out[(k +% 1) & 31];
 \\    }
 \\    return hm5_v ^ @as(u128, io4_v ^ abs_d ^ shr_s ^ al_p ^ xh ^ @as(u32, @truncate(sh_r)) ^ k);
 \\}
 \\
;
const rp49 = try canonicalizeDocument(gpa, p92_pos, all_rules, 3);
defer gpa.free(rp49.source);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "@as(u32, @min(x, 100)) * 3") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "@as(u128, x64) * 2") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "if (a >= b) a - b else b - a") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "x - ((x >> 1) & 0x55555555)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "((dlen +% stride) - 1) & ~(stride - 1)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "+ 0x9E3779B9") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "(@as(usize, 1) << @intCast(lgwin)) + 16") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "out[m - 3]") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "while (i < (4 * 11)) : (i += 1)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "k = (i - Nk92) * 4;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp49.source, "(k + 1) & 31") != null);
const p92_neg =
 \\pub fn trapFa80WrappingSumSubOne(r2t: u32, unit_raw: u32) u32 {
 \\    const unit: u32 = (unit_raw & 0x7C) | 8;
 \\    return (r2t +% (unit - 1)) -% 1;
 \\}
 \\pub fn trapFa80Ilp32Shl32(lgwin: u32) usize {
 \\    if (lgwin <= 31) {
 \\        return (@as(usize, 1) << @intCast(lgwin)) +% 0x80000001;
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapFa80WrongBranchSub(a: u32, b: u32) u32 {
 \\    return if (a >= b) b -% a else a -% b;
 \\}
 \\pub fn trapFa80AndElseSub(v: u32, c: bool) u32 {
 \\    return if ((v < 4) and c) 0 else v -% 4;
 \\}
 \\pub fn trapFa80Step2UnboundedUsize(i_in: usize, n: usize, s: [*]const u8) usize {
 \\    var i: usize = i_in;
 \\    while ((i < n) and (s[i] != 0)) : (i +%= 2) {}
 \\    return i;
 \\}
 \\pub fn trapIo12WriteInIfCond(c: bool) u32 {
 \\    var i: u32 = 5;
 \\    var acc: u32 = 0;
 \\    if (blk: { i = if (c) 0 else 5; break :blk c; }) {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\    }
 \\    return acc;
 \\}
 \\pub fn trapIo18LabeledOuterWhile() u32 {
 \\    var i: u32 = 5;
 \\    var acc: u32 = 0;
 \\    var once: bool = true;
 \\    outer: while (once) {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\        if (once) {
 \\            once = false;
 \\            i = 0;
 \\            continue :outer;
 \\        }
 \\    }
 \\    return acc;
 \\}
 \\pub const P64_W: u64 = 4;
 \\pub const CI64_W: i64 = 4;
 \\pub fn trapFa80ConstU64WidensU32(x: u32) u64 {
 \\    if (x >= 4 and x <= 0x60000000) {
 \\        return (x -% P64_W) *% 4;
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapFa80ConstI64WidensU32(x: u32) i64 {
 \\    if (x >= 4 and x <= 0x60000000) {
 \\        return (x -% CI64_W) *% 4;
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapIo19DeferBeforeBlock() u32 {
 \\    var i: u32 = 5;
 \\    var acc: u32 = 0;
 \\    {
 \\        defer i = 0;
 \\    }
 \\    {
 \\        while (i < 10) : (i += 1) {
 \\            acc ^= i -% 3;
 \\        }
 \\    }
 \\    return acc;
 \\}
 \\
;
const rn49 = try canonicalizeDocument(gpa, p92_neg, all_rules, 5);
defer gpa.free(rn49.source);
try std.testing.expectEqualStrings(p92_neg, rn49.source);
if (has_real_audit) try std.testing.expect(rn49.final_audit.totalHits() == rn49.initial_audit.totalHits()); } {
const p93_pos =
 \\pub const MIN_PG93: usize = 0x1000;
 \\pub fn fa81AndAssayerRestorationsPos(
 \\    keys: []const u16, target: u16, tag: u32, src: []const u8, off_raw: u32,
 \\    a8: u8, b8: u8, hex_c: u32, out: *[32]u32, cur_cap: usize
 \\) usize {
 \\    const d_sq_b: u32 = if (a8 >= b8) a8 -% b8 else b8 -% a8;
 \\    const sq_v: u32 = d_sq_b *% d_sq_b;
 \\    var nib: u32 = 0;
 \\    if ((hex_c >= 0x41) and (hex_c <= 0x46)) {
 \\        nib = (hex_c -% 0x41) +% 10;
 \\    }
 \\    var m: u32 = 5;
 \\    switch (tag) {
 \\        1 => {
 \\            while (m < 10) : (m += 1) {
 \\                out[m] = out[m -% 3];
 \\            }
 \\        },
 \\        else => {},
 \\    }
 \\    var gi: usize = 0;
 \\    const gn: usize = keys.len;
 \\    while (gn > gi) : (gi +%= 1) {
 \\        out[gi & 31] ^= keys[gi];
 \\    }
 \\    var lo: usize = 0;
 \\    var hi: usize = keys.len;
 \\    while (lo < hi) {
 \\        const mid: usize = lo +% ((hi -% lo) >> 1);
 \\        if (keys[mid] < target) {
 \\            lo = mid +% 1;
 \\        } else {
 \\            hi = mid;
 \\        }
 \\    }
 \\    var cap: usize = if (cur_cap > 0x1FFFFFFF) 0x20000000 else cur_cap *% 2;
 \\    while ((cap <= 0x20000000) and (cap < 0x40000000)) {
 \\        cap *%= 2;
 \\    }
 \\    var tot: u32 = 0;
 \\    const lim: usize = if (src.len > 1024) 1024 else src.len;
 \\    for (0..lim) |idx| {
 \\        const seg: u32 = src[idx] & 15;
 \\        tot +%= seg;
 \\    }
 \\    var al_v: usize = src.len;
 \\    if (al_v >= MIN_PG93) {
 \\        al_v = al_v -% MIN_PG93;
 \\    }
 \\    var dec_l: usize = src.len;
 \\    dec_l -%= dec_l / @as(usize, 77);
 \\    const src_len: usize = src.len;
 \\    const off: usize = off_raw & 0x0FFF;
 \\    if ((src_len < 4) or (off > (src_len - 4))) return lo ^ cap ^ tot ^ sq_v ^ nib ^ al_v ^ dec_l;
 \\    const rem: usize = src_len -% off;
 \\    const b3: usize = src[off +% 3];
 \\    return lo ^ cap ^ tot ^ sq_v ^ nib ^ al_v ^ dec_l ^ rem ^ b3;
 \\}
 \\
;
const rp50 = try canonicalizeDocument(gpa, p93_pos, all_rules, 3);
defer gpa.free(rp50.source);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "const sq_v: u32 = d_sq_b * d_sq_b;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "nib = (hex_c - 0x41) + 10;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "out[m - 3]") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "while (gn > gi) : (gi += 1)") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "const mid: usize = lo + ((hi - lo) >> 1);") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "lo = mid + 1;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "else cur_cap * 2;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "cap *= 2;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "tot += seg;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "al_v = al_v - MIN_PG93;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "dec_l -= dec_l / 77;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "const rem: usize = src_len - off;") != null);
try std.testing.expect(std.mem.indexOf(u8, rp50.source, "src[off + 3]") != null);
const p93_neg =
 \\pub fn trapFa81MidPlusOneUnderLe(lo_in: usize, hi_in: usize) usize {
 \\    var lo: usize = lo_in;
 \\    const hi: usize = hi_in;
 \\    while (lo <= hi) {
 \\        const mid: usize = lo + ((hi - lo) >> 1);
 \\        lo = mid +% 1;
 \\        if (lo == 0) break;
 \\    }
 \\    return lo;
 \\}
 \\pub fn trapFa81ForAccumInNestedWhile(n_in: usize, cond: *bool) u32 {
 \\    const lim: usize = if (n_in > 100) 100 else n_in;
 \\    var tot: u32 = 0;
 \\    while (cond.*) {
 \\        for (0..lim) |_| {
 \\            tot +%= 50000000;
 \\        }
 \\    }
 \\    return tot;
 \\}
 \\pub fn trapFa81ForAccumOverflowIlp32(n_in: usize) usize {
 \\    const lim: usize = if (n_in > 100000) 100000 else n_in;
 \\    var tot: usize = 0;
 \\    for (0..lim) |_| {
 \\        tot +%= 50000;
 \\    }
 \\    return tot;
 \\}
 \\pub fn trapFa81CapDiffConstExceedsK(src: []const u8, off_raw: u32) u8 {
 \\    const off: usize = off_raw;
 \\    if ((src.len < 4) or (off > (src.len - 4))) return 0;
 \\    return src[off +% 5];
 \\}
 \\pub fn trapFa81ShiftZeroNotMidpoint(lo: usize, hi: usize) usize {
 \\    if (lo <= hi) {
 \\        return lo +% ((hi - lo) >> 0);
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapFa81LabeledSwitchMono(tag: u32, out: *[16]u32) void {
 \\    var m: u32 = 5;
 \\    sw: switch (tag) {
 \\        1 => {
 \\            while (m < 10) : (m += 1) {
 \\                out[m] = out[m -% 3];
 \\            }
 \\            m = 0;
 \\            continue :sw 2;
 \\        },
 \\        else => {},
 \\    }
 \\}
 \\pub fn trapFa81EscapingRefAlias(p_out: **u32) u32 {
 \\    var x: u32 = 10;
 \\    p_out.* = &x;
 \\    if (x >= 5) {
 \\        p_out.*.* = 0;
 \\        return x -% 5;
 \\    }
 \\    return 0;
 \\}
 \\pub fn trapFa81WhileAccumInOuterFor(n: usize) u32 {
 \\    var d: u32 = 1;
 \\    for (0..n) |_| {
 \\        var x: u64 = 64;
 \\        while (x >= 8) {
 \\            x >>= 3;
 \\            d +%= 3000000000;
 \\        }
 \\    }
 \\    return d;
 \\}
 \\pub fn trapFa81WhileShrSkippedByContinue(x_in: u64) u32 {
 \\    var x: u64 = x_in;
 \\    var d: u32 = 1;
 \\    while (x >= 8) {
 \\        d +%= 1;
 \\        if (d != 0) continue;
 \\        x >>= 3;
 \\    }
 \\    return d;
 \\}
 \\
;
const rn50 = try canonicalizeDocument(gpa, p93_neg, all_rules, 5);
defer gpa.free(rn50.source);
try std.testing.expectEqualStrings(p93_neg, rn50.source);
if (has_real_audit) try std.testing.expect(rn50.final_audit.totalHits() == rn50.initial_audit.totalHits()); } }
fn spliceFullDoc(alloc: Allocator, core_src: []const u8, orig_full: []const u8) ![]u8 {
var spdx_prefix: []const u8 = "";
if (std.mem.startsWith(u8, orig_full, "// SPDX-License-Identifier:") and !std.mem.startsWith(u8, core_src, "// SPDX-License-Identifier:")) {
if (std.mem.indexOfScalar(u8, orig_full, '\n')) |nl| {
spdx_prefix = orig_full[0 .. nl + 1]; }
} else if (std.mem.startsWith(u8, orig_full, "// c2zig ") and !std.mem.startsWith(u8, core_src, "// c2zig ")) {
if (std.mem.indexOfScalar(u8, orig_full, '\n')) |nl| {
spdx_prefix = orig_full[0 .. nl + 1]; } }
const trimmed_core = std.mem.trimEnd(u8, core_src, " \t\r\n");
if (std.mem.indexOf(u8, orig_full, "// <C_ABI_ORACLE_SHIM>")) |idx| {
return std.fmt.allocPrint(alloc, "{s}{s}\n\n{s}", .{ spdx_prefix, trimmed_core, orig_full[idx..] }); }
var pos: usize = 0;
while (pos < orig_full.len) {
if (pos == 0 or orig_full[pos - 1] == '\n') {
var p = pos;
while (p < orig_full.len and (orig_full[p] == ' ' or orig_full[p] == '\t')) : (p += 1) {}
if (p + 5 <= orig_full.len and std.mem.eql(u8, orig_full[p .. p + 4], "test") and (orig_full[p + 4] == ' ' or orig_full[p + 4] == '"')) {
return std.fmt.allocPrint(alloc, "{s}{s}\n\n{s}", .{ spdx_prefix, trimmed_core, orig_full[pos..] }); } }
pos += 1; }
return std.fmt.allocPrint(alloc, "{s}{s}\n", .{ spdx_prefix, trimmed_core }); }
pub fn restoreV54UnanchoredU64ShiftMasks(gpa: Allocator, src_in: []const u8) ![:0]u8 {
var arena = std.heap.ArenaAllocator.init(gpa);
defer arena.deinit();
const a = arena.allocator();
const zsrc = try a.dupeSentinel(u8, src_in, 0);
var tree = try Ast.parse(a, zsrc, .{ .mode = .zig });
if (tree.errors.len != 0) return gpa.dupeSentinel(u8, src_in, 0);
var sem = try buildSemanticIndex(a, &tree);
var edits: std.ArrayListUnmanaged(SpanEdit) = .empty;
var ni: u32 = 1;
while (ni < tree.nodes.len) : (ni += 1) {
const node: Ast.Node.Index = @enumFromInt(ni);
if (tree.nodeTag(node) != .sub_wrap) continue;
const lhs, const rhs = tree.nodeData(node).node_and_node;
const lu = unwrapGrouped(&tree, lhs);
const ru = unwrapGrouped(&tree, rhs);
if (tree.nodeTag(ru) != .number_literal or !std.mem.eql(u8, trimSrc(&tree, ru), "1")) continue;
if (tree.nodeTag(lu) != .shl) continue;
const sl, const sr = tree.nodeData(lu).node_and_node;
const slu = unwrapGrouped(&tree, sl);
const sru = unwrapGrouped(&tree, sr);
if (tree.nodeTag(slu) != .number_literal or !std.mem.eql(u8, trimSrc(&tree, slu), "1")) continue;
if (!isNonNegLitNode(&tree, sru)) continue;
const kv = parseNonNegIntOrCharLit(trimSrc(&tree, sru)) orelse continue;
if (kv == 0 or kv >= 64) continue;
if (!hasShiftSinkAnchorOfType(&sem, ni, "u64")) continue;
const sp = nodeSpan(&tree, slu);
try edits.append(a, .{
.start = sp.start, .end = sp.end, .replacement = "@as(u64, 1)", .rule_id = .FA6_peer_anchored_lit_and_narrow_cmp_peel, }); }
if (edits.items.len == 0) return gpa.dupeSentinel(u8, src_in, 0);
if (try renderAppliedSpanEdits(gpa, zsrc, edits.items)) |restored_z| {
return restored_z; }
return gpa.dupeSentinel(u8, src_in, 0); }
test {
try runAssayerSelfTests(std.testing.allocator); }
